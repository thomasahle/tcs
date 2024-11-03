import torch
import torch.nn as nn
import torch.nn.functional as F
import torch.optim as optim
from torch.utils.data import Dataset, DataLoader
from transformers import BertTokenizer, BertModel, logging
from datasets import load_dataset
from tqdm import tqdm

# Set transformers logging to error only
logging.set_verbosity_error()

# Load MS MARCO dataset
dataset = load_dataset("ms_marco", "v1.1")

# Initialize BERT tokenizer and model
tokenizer = BertTokenizer.from_pretrained('bert-base-uncased')
bert_model = BertModel.from_pretrained('bert-base-uncased')

class MSMARCODataset(Dataset):
    def __init__(self, dataset, split='train', max_passages=10):
        self.dataset = dataset[split]
        self.max_passages = max_passages
        
    def __len__(self):
        return len(self.dataset)
    
    def __getitem__(self, idx):
        item = self.dataset[idx]
        query = item['query']
        passages = item['passages']['passage_text'][:self.max_passages]
        labels = item['passages']['is_selected'][:self.max_passages]
        
        return query, passages, labels

class TwoTowerModel(nn.Module):
    def __init__(self, bert_model, hidden_size=768, output_size=128):
        super(TwoTowerModel, self).__init__()
        self.bert = bert_model
        self.query_tower = nn.Linear(hidden_size, output_size)
        self.passage_tower = nn.Linear(hidden_size, output_size)
        
    def forward(self, input_ids, attention_mask, token_type_ids=None):
        outputs = self.bert(input_ids=input_ids, attention_mask=attention_mask, token_type_ids=token_type_ids)
        pooled_output = outputs.pooler_output
        return pooled_output

    def get_embeddings(self, pooled_output, is_query):
        if is_query:
            return self.query_tower(pooled_output)
        else:
            return self.passage_tower(pooled_output)

def encode_batch(texts, max_length=128):
    return tokenizer(texts, padding='max_length', truncation=True, max_length=max_length, return_tensors='pt', clean_up_tokenization_spaces=False)

def contrastive_loss(query_embeds, passage_embeds, labels, mask, temperature=0.1):
    """
    Compute contrastive loss for the batch.
    
    Args:
    - query_embeds: tensor of shape (batch_size, dim)
    - passage_embeds: tensor of shape (batch_size, n_passages, dim)
    - labels: tensor of shape (batch_size, n_passages)
    - mask: tensor of shape (batch_size, n_passages)
    - temperature: scalar for scaling the similarity scores
    
    Returns:
    - loss: scalar tensor
    """
    batch_size, n_passages, dim = passage_embeds.shape
    
    # Reshape query_embeds to (batch_size, 1, dim) for broadcasting
    query_embeds = query_embeds.unsqueeze(1)
    
    # Compute similarity scores
    scores = torch.sum(query_embeds * passage_embeds, dim=-1) / temperature  # shape: (batch_size, n_passages)
    
    # Apply mask to scores
    scores = scores.masked_fill(~mask, -1e9)
    
    # Compute log probabilities
    log_probs = F.log_softmax(scores, dim=-1)
    
    # Compute loss
    loss = -torch.sum(labels * log_probs * mask) / torch.sum(mask)
    
    return loss

# Hyperparameters
batch_size = 16
num_epochs = 5
learning_rate = 1e-4
max_passages = 10

# Initialize dataset and dataloader
train_dataset = MSMARCODataset(dataset, max_passages=max_passages)
train_dataloader = DataLoader(train_dataset, batch_size=batch_size, shuffle=True, collate_fn=lambda x: x)

# Initialize model, optimizer, and move to GPU if available
device = torch.device('cuda' if torch.cuda.is_available() else 'cpu')
model = TwoTowerModel(bert_model).to(device)
optimizer = optim.Adam(model.parameters(), lr=learning_rate)

# Training loop
for epoch in range(num_epochs):
    model.train()
    total_loss = 0
    
    for batch in tqdm(train_dataloader, desc=f"Epoch {epoch+1}/{num_epochs}"):
        queries, passages_list, labels_list = zip(*batch)
        
        # Encode queries
        query_inputs = encode_batch(queries).to(device)
        query_outputs = model(**query_inputs)
        query_embeds = model.get_embeddings(query_outputs, is_query=True)
        
        # Encode passages and create labels tensor
        max_passages_in_batch = max(len(passages) for passages in passages_list)
        passage_embeds = torch.zeros(len(queries), max_passages_in_batch, model.query_tower.out_features).to(device)
        labels = torch.zeros(len(queries), max_passages_in_batch).to(device)
        mask = torch.zeros(len(queries), max_passages_in_batch, dtype=torch.bool).to(device)
        
        for i, (passages, passage_labels) in enumerate(zip(passages_list, labels_list)):
            passage_inputs = encode_batch(passages).to(device)
            passage_outputs = model(**passage_inputs)
            passage_embed = model.get_embeddings(passage_outputs, is_query=False)
            passage_embeds[i, :len(passages)] = passage_embed
            labels[i, :len(passages)] = torch.tensor(passage_labels, dtype=torch.float).to(device)
            mask[i, :len(passages)] = True
        
        # Compute loss
        loss = contrastive_loss(query_embeds, passage_embeds, labels, mask)
        
        # Backward pass and optimization
        optimizer.zero_grad()
        loss.backward()
        optimizer.step()
        
        total_loss += loss.item()
    
    avg_loss = total_loss / len(train_dataloader)
    print(f"Epoch {epoch+1}/{num_epochs}, Average Loss: {avg_loss:.4f}")

print("Training completed!")

# Save the model
torch.save(model.state_dict(), 'ms_marco_two_tower_model.pth')
print("Model saved to ms_marco_two_tower_model.pth")
