import torch
import torch.nn.functional as F
from torch.autograd import gradcheck
import torch.autograd.profiler as profiler

class LogDTP(torch.autograd.Function):
    @staticmethod
    def forward(ctx, P, logtx, logty):
        lr = torch.outer(torch.exp(logtx), torch.exp(logty))
        T = P * lr
        c = T.sum()
        T = T / c
        DTP = F.kl_div(torch.log(P).flatten(), T.flatten(), reduction='sum')
        ctx.save_for_backward(P, logtx, logty, DTP, T, c)
        return torch.log(DTP)

    @staticmethod
    def backward(ctx, grad_output):
        P, logtx, logty, DTP, T, c = ctx.saved_tensors

        l = torch.exp(logtx)
        r = torch.exp(logty)
        logc = torch.log(c)

        logTX = torch.log(T.sum(dim=1))
        logTY = torch.log(T.sum(dim=0))

        partl = P @ (r * (1 + logty - logc))
        partl += - (P @ r) * (DTP + 1 - logtx)
        gradl = grad_output * partl * l / c / DTP

        partr = (l * (1 + logtx - logc)) @ P
        partr += - (l @ P) * (DTP + 1 - logty)
        gradr = grad_output * partr * r / c / DTP

        return None, gradl, gradr

class LogDMarginals(torch.autograd.Function):
    """ Computes log(D(T_X|P_X) + D(T_Y|P_Y)) """
    @staticmethod
    def forward(ctx, P, logtx, logty):
        lr = torch.outer(torch.exp(logtx), torch.exp(logty))
        T = P * lr
        c = T.sum()
        T = T / c

        logPX = torch.log(P.sum(dim=1))
        logPY = torch.log(P.sum(dim=0))
        TX = T.sum(dim=1)
        TY = T.sum(dim=0)
        DX = F.kl_div(logPX, TX, reduction='sum')
        DY = F.kl_div(logPY, TY, reduction='sum')

        ctx.save_for_backward(P, logtx, logty, DX, DY, TX, TY, c)

        return torch.log(DX + DY)

    @staticmethod
    def backward(ctx, grad_output):
        P, logtx, logty, DX, DY, TX, TY, c = ctx.saved_tensors
        PX = P.sum(dim=1)
        PY = P.sum(dim=0)

        # Note, logtx and logty are un-normalized, so they don't
        # actually equal log(TX) and log(TY)
        l = torch.exp(logtx)
        r = torch.exp(logty)

        partlx = (P @ r) * (torch.log(TX) - torch.log(PX) - DX)
        partly = P @ (r * (torch.log(TY) - torch.log(PY) - DY))

        gradl = grad_output * (partlx + partly) * l / c / (DX + DY)

        partry = (l @ P) * (torch.log(TY) - torch.log(PY) - DY)
        partrx = (l * (torch.log(TX) - torch.log(PX) - DX)) @ P

        gradr = grad_output * (partry + partrx) * r / c / (DX + DY)

        return None, gradl, gradr

class HCLossOld(torch.autograd.Function):
    @staticmethod
    def forward(ctx, P, alpha, beta, logl, logr):
        l = torch.exp(logl)
        r = torch.exp(logr)

        T = P * torch.outer(l, r)
        c = T.sum()
        T = T / c
        DTP = F.kl_div(torch.log(P).flatten(), T.flatten(), reduction='sum')

        logPX = torch.log(P.sum(dim=1))
        logPY = torch.log(P.sum(dim=0))
        logTX = torch.log(T.sum(dim=1))
        logTY = torch.log(T.sum(dim=0))
        DX = F.kl_div(logPX, logTX, log_target=True, reduction='sum')
        DY = F.kl_div(logPY, logTY, log_target=True, reduction='sum')
        denom = DX / alpha + DY / beta

        ctx.save_for_backward(P, logPX, logPY, torch.tensor(alpha), torch.tensor(beta), logl, logr, l, r, logTX, logTY, DX, DY, DTP, c, denom)

        return torch.log(DTP) - torch.log(denom)

    @staticmethod
    def backward(ctx, grad_output):
        P, logPX, logPY, alpha, beta, logl, logr, l, r, logTX, logTY, DX, DY, DTP, c, denom = ctx.saved_tensors
        logc = torch.log(c)
        Pr = P @ r
        lP = l @ P

        # Gradient for DTP
        partl = P @ (r * (logr - logc))
        partl += - Pr * (DTP - logl)
        gradl = partl * l / c / DTP

        partr = (l * (logl - logc)) @ P
        partr += - lP * (DTP - logr)
        gradr = partr * r / c / DTP

        # Gradient for DX + DY
        partlx = Pr * (logTX - logPX - DX)
        partly = P @ (r * (logTY - logPY - DY))
        gradl -= (partlx/alpha + partly/beta) * l / c / denom

        partrx = (l * (logTX - logPX - DX)) @ P
        partry = lP * (logTY - logPY - DY)
        gradr -= (partrx/alpha + partry/beta) * r / c / denom

        return None, None, None, grad_output * gradl, grad_output * gradr


class HCLoss(torch.autograd.Function):
    @staticmethod
    def forward(ctx, P, alpha, beta, logl, logr):
        l = torch.exp(logl)
        r = torch.exp(logr)

        T = P * torch.outer(l, r)
        c = T.sum()
        T = T / c
        DTP = F.kl_div(torch.log(P).flatten(), T.flatten(), reduction='sum')

        logPX = torch.log(P.sum(dim=1))
        logPY = torch.log(P.sum(dim=0))
        logTX = torch.log(T.sum(dim=1))
        logTY = torch.log(T.sum(dim=0))
        DX = F.kl_div(logPX, logTX, log_target=True, reduction='sum')
        DY = F.kl_div(logPY, logTY, log_target=True, reduction='sum')
        denom = DX / alpha + DY / beta

        ctx.save_for_backward(P, logPX, logPY, torch.tensor(alpha), torch.tensor(beta), logl, logr, l, r, logTX, logTY, DTP, c, denom)

        return torch.log(DTP) - torch.log(denom)

    @staticmethod
    def backward(ctx, grad_output):
        P, logPX, logPY, alpha, beta, logl, logr, l, r, logTX, logTY, DTP, c, denom = ctx.saved_tensors
        logc = torch.log(c)

        # Gradient for DTP
        M0 = logl[:, None] + logr[None, :] - logc

        # M1 = (logTX - logPX)[:, None] / alpha \
        #    + (logTY - logPY)[None, :] / beta
        M1 = (logl + (P@r).log() - logc - logPX)[:, None] / alpha \
           + ((l@P).log() + logr - logc - logPY)[None, :] / beta

        M = P * (M0/DTP - M1/denom) / c

        # Turns out the goal should probably be to set
        # M0/DTP - M1/denom = 0.
        # This is where Newton should focus.
        # Or maybe on
        # M0*denom - M1*DTP = 0.

        # This is n^2 equations but 2n unknowns.
        # But we can also split up and get two indivudal equations.
        # Basically Boyd, but log'ed.

        #logl * denom = (logTX - logPX) * DTP / alpha
        #logr * denom = (logTY - logPY) * DTP / beta

        gradl = l * (M @ r)
        gradr = (l @ M) * r

        return None, None, None, grad_output * gradl, grad_output * gradr

def dummy_HCLoss(P, alpha, beta, logl, logr, use_custom_backward):
    if use_custom_backward == 'new':
        loss = HCLoss.apply(P, alpha, beta, logl, logr)
    elif use_custom_backward == 'old':
        loss = HCLossOld.apply(P, alpha, beta, logl, logr)
    else:
        l = torch.exp(logl)
        r = torch.exp(logr)

        T = P * torch.outer(l, r)
        c = T.sum()
        T = T / c
        DTP = F.kl_div(torch.log(P).flatten(), T.flatten(), reduction='sum')

        logPX = torch.log(P.sum(dim=1))
        logPY = torch.log(P.sum(dim=0))
        logTX = torch.log(T.sum(dim=1))
        logTY = torch.log(T.sum(dim=0))
        DX = F.kl_div(logPX, logTX, log_target=True, reduction='sum')
        DY = F.kl_div(logPY, logTY, log_target=True, reduction='sum')
        denom = DX / alpha + DY / beta

        loss = torch.log(DTP) - torch.log(denom)

    loss.backward()

def main():
    torch.manual_seed(42)

    # Forward pass using standard PyTorch operations
    n = 5
    logP = torch.randn(n, n, requires_grad=False, dtype=torch.double)
    logP = F.log_softmax(logP.flatten(), dim=0).reshape(n, n)
    P = torch.exp(logP)
    assert abs(P.sum() - 1) < 1e-6

    logtx = torch.randn(n, requires_grad=True, dtype=torch.double)
    logty = torch.randn(n, requires_grad=True, dtype=torch.double)

    test = gradcheck(LogDTP.apply, (P, logtx, logty), eps=1e-6, atol=1e-4)
    print(f"Gradcheck DTP passed: {test}")

    test = gradcheck(LogDMarginals.apply, (P, logtx, logty), eps=1e-6, atol=1e-4)
    print(f"Gradcheck Marginals passed: {test}")

    alpha, beta = 1.2, 1.3
    test = gradcheck(HCLoss.apply, (P, alpha, beta, logtx, logty), eps=1e-6, atol=1e-4)
    print(f"Gradcheck HCLoss passed: {test}")

def profile():
    n = 1000
    logP = torch.randn(n, n, requires_grad=False, dtype=torch.double)
    logP = F.log_softmax(logP.flatten(), dim=0).reshape(n, n)
    P = torch.exp(logP)
    logl = torch.randn(n, requires_grad=True, dtype=torch.double)
    logr = torch.randn(n, requires_grad=True, dtype=torch.double)
    alpha = 1
    beta = 1

    # Warmup
    with profiler.profile(record_shapes=True) as prof:
        dummy_HCLoss(P, alpha, beta, logl, logr, use_custom_backward=None)

    # Profile old backward
    with profiler.profile(record_shapes=True) as prof:
        dummy_HCLoss(P, alpha, beta, logl, logr, use_custom_backward='old')

    print("Old backward:")
    print(prof.key_averages().table(sort_by="cpu_time_total"))

    # Profile custom backward
    with profiler.profile(record_shapes=True) as prof:
        dummy_HCLoss(P, alpha, beta, logl, logr, use_custom_backward='new')

    print("Custom backward:")
    print(prof.key_averages().table(sort_by="cpu_time_total"))

    # Profile built-in autograd
    with profiler.profile(record_shapes=True) as prof:
        dummy_HCLoss(P, alpha, beta, logl, logr, use_custom_backward=None)

    print("\nBuilt-in autograd:")
    print(prof.key_averages().table(sort_by="cpu_time_total"))

if __name__ == '__main__':
    main()
    #profile()

