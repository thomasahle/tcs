
import torch
import torch.nn as nn
import torch.optim as optim
from torch.utils.data import DataLoader, Dataset
from transformers import BertTokenizer, BertModel
from datasets import load_dataset

# Configuration
BATCH_SIZE = 32
EMBEDDING_DIM = 768
LEARNING_RATE = 1e-5
EPOCHS = 3

# Load MS MARCO dataset
dataset = load_dataset('ms_marco', 'v2.1', split='train[:1%]')

# Initialize BERT model and tokenizer
tokenizer = BertTokenizer.from_pretrained('bert-base-uncased', clean_up_tokenization_spaces=False)
bert_model = BertModel.from_pretrained('bert-base-uncased')

# Dataset class
class MSMarcoDataset(Dataset):
    def __init__(self, data, tokenizer, max_length=128):
        self.data = data
        self.tokenizer = tokenizer
        self.max_length = max_length

    def __len__(self):
        return len(self.data)

    def __getitem__(self, idx):
        query = self.data[idx]['query']
        passages = self.data[idx]['passages']
        is_selected = passages['is_selected']
        passage_texts = passages['passage_text']

        # Tokenize query and passages
        query_enc = self.tokenizer(query, max_length=self.max_length, padding='max_length', truncation=True, return_tensors='pt')
        passage_encs = [self.tokenizer(p, max_length=self.max_length, padding='max_length', truncation=True, return_tensors='pt') for p in passage_texts]

        # Squeeze to remove single-dimensional entries from the shape
        query_enc = {key: val.squeeze(0) for key, val in query_enc.items()}
        passage_encs = [{key: val.squeeze(0) for key, val in enc.items()} for enc in passage_encs]

        return query_enc, passage_encs, torch.tensor(is_selected)

# DataLoader
train_dataset = MSMarcoDataset(dataset, tokenizer)
train_loader = DataLoader(train_dataset, batch_size=BATCH_SIZE, shuffle=True)

# Two-Tower Model
class TwoTowerModel(nn.Module):
    def __init__(self, bert_model):
        super(TwoTowerModel, self).__init__()
        self.bert = bert_model
        self.query_tower = nn.Sequential(
            nn.Linear(EMBEDDING_DIM, 128),
            nn.ReLU(),
            nn.Linear(128, 64)
        )
        self.doc_tower = nn.Sequential(
            nn.Linear(EMBEDDING_DIM, 128),
            nn.ReLU(),
            nn.Linear(128, 64)
        )

    def forward(self, query_enc, doc_encs):
        query_emb = self.query_tower(self.bert(**query_enc).pooler_output)
        doc_embs = torch.stack([self.doc_tower(self.bert(**enc).pooler_output) for enc in doc_encs])
        return query_emb, doc_embs

# Initialize model, loss, and optimizer
model = TwoTowerModel(bert_model)
contrastive_loss = nn.CosineEmbeddingLoss(margin=0.5)
optimizer = optim.Adam(model.parameters(), lr=LEARNING_RATE)

# Training loop
def train_model(model, dataloader, criterion, optimizer, epochs):
    model.train()
    for epoch in range(epochs):
        epoch_loss = 0.0
        for batch in dataloader:
            query_enc, passage_encs, is_selected = batch

            query_emb, doc_embs = model(query_enc, passage_encs)

            optimizer.zero_grad()

            # Compute the loss based on is_selected
            loss = 0
            for i, doc_emb in enumerate(doc_embs):
                target = 1 if is_selected[i].item() == 1 else -1
                loss += criterion(query_emb, doc_emb, torch.tensor([target]).to(query_emb.device))

            loss /= len(doc_embs)  # Average loss over all passages
            loss.backward()
            optimizer.step()

            epoch_loss += loss.item()

        print(f"Epoch {epoch + 1}/{epochs}, Loss: {epoch_loss / len(dataloader)}")

# Train the model
train_model(model, train_loader, contrastive_loss, optimizer, EPOCHS)
