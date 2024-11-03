import torch
import torch.nn.functional as F
from torch import autograd
from torch.distributions import Dirichlet


def myloss(P, T, alpha, beta):
    PX = P.sum(dim=1)
    PY = P.sum(dim=0)
    TX = T.sum(dim=1)
    TY = T.sum(dim=0)
    if torch.allclose(T, P):
        # In the limit I think we get something like the ahlswede-gacs
        # max-correlation bound. But we can also just use the taylor
        # series like this.
        D1 = ((T-P)**2/T).sum() / 2
        DX = ((TX-PX)**2/TX).sum() / 2
        DY = ((TY-PY)**2/TY).sum() / 2
    else:
        D1 = F.kl_div(torch.log(P).flatten(), T.flatten(), reduction='sum')
        DX = F.kl_div(torch.log(PX), TX, reduction='sum')  # D(T_X | P_X)
        DY = F.kl_div(torch.log(PY), TY, reduction='sum')  # D(T_Y | P_Y)
    return D1/(DX/alpha + DY/beta)


def KL(T, P):
    return F.kl_div(P.flatten().log(), T.flatten(), reduction='sum')

def hessian(f, x):
    n = x.shape[0]
    grad = autograd.grad(f(x), x, create_graph=True)[0]
    hessian = torch.zeros(n, n)
    for i in range(n):
        grad_i_grad = autograd.grad(grad[i], x, retain_graph=True)[0]
        hessian[i] = grad_i_grad
    return grad, hessian

def newton0(P, alpha, beta, its=10, verbose=True):
    n, _ = P.shape
    PX = P.sum(dim=1)
    PY = P.sum(dim=0)
    def inner(T):
        T = T.exp().reshape(n, n) * P
        T = T / T.sum()
        DT = KL(T, P)
        TX, TY = T.sum(axis=1), T.sum(axis=0)
        DX, DY = KL(TX, PX), KL(TY, PY)
        return DT/(DX/alpha + DY/beta)

    T = torch.randn(n**2, requires_grad=True)
    for it in range(its):
        grad, hess = hessian(inner, T)
        with torch.no_grad():
            #print(hess)
            # T -= hess.inverse() @ grad
            #T -= torch.linalg.solve(grad[:,None], hess).squeeze()
            T -= torch.linalg.solve(hess, grad)

            if verbose:
                T0 = T.exp().reshape(n, n) * P
                T0 /= T0.sum()
                l = myloss(P,T0,alpha,beta)
                print(it, l)

    T0 = T.detach().exp().reshape(n, n) * P
    T0 /= T0.sum()
    return T0

def newton1(P, alpha, beta, its=10, verbose=True):
    n, _ = P.shape
    PX = P.sum(dim=1)
    PY = P.sum(dim=0)

    def xtoT(x):
        l, r = x.reshape(2, n).exp()
        T = torch.outer(l, r) * P
        return T / T.sum()

    def inner(x):
        T = xtoT(x)
        DT = KL(T, P)
        TX, TY = T.sum(axis=1), T.sum(axis=0)
        DX, DY = KL(TX, PX), KL(TY, PY)
        return DT/(DX/alpha + DY/beta)
        #return torch.log(DT) - torch.log(DX / alpha + DY / beta)

    x = torch.randn(2*n)
    #x = torch.cat([
    #    Dirichlet(PX).sample(),
    #    Dirichlet(PY).sample(),
    #]).log()
    x.requires_grad=True
    for it in range(its):
        grad, hess = hessian(inner, x)
        with torch.no_grad():
            #print(grad)
            #print(hess)
            #print(hess.inverse())
            #x -= hess.inverse() @ grad
            try:
                x -= torch.linalg.solve(hess+torch.eye(2*n)*1e-6, grad)
            except torch._C._LinAlgError:
                break

            if verbose:
                l = myloss(P,xtoT(x),alpha,beta)
                print(it, l)

    return xtoT(x)


def newton2(P, alpha, beta, its=10, verbose=True):
    n, _ = P.shape
    PX = P.sum(dim=1)
    PY = P.sum(dim=0)

    def xtoT(x):
        l, r = x.reshape(2, n)
        T = torch.outer(l, r) * P
        # assert abs(T.sum() - 1) < 1e-6
        return T / T.sum()

    def inner(x):
        T = xtoT(x)
        DT = KL(T, P)
        TX, TY = T.sum(axis=1), T.sum(axis=0)
        DX, DY = KL(TX, PX), KL(TY, PY)
        #return DT/(DX/alpha + DY/beta)
        return torch.log(DT) - torch.log(DX / alpha + DY / beta)

    x = torch.randn(2*n, requires_grad=True).exp()
    for it in range(its):
        with torch.no_grad():
            # Let's always enforce the correct scaling on x
            l, r = x.reshape(2, n)
            T = torch.outer(l, r) * P
            x /= T.sum()**.5

            if verbose:
                print(it, myloss(P,xtoT(x),alpha,beta))

        grad, hess = hessian(inner, x)

        with torch.no_grad():
            # TODO: torch.solve(grad, hess)
            #x -= hess.inverse() @ grad
            x -= torch.linalg.solve(hess, grad)

    return xtoT(x)


def newton3(P, alpha, beta, its=10, verbose=True):
    n, _ = P.shape
    PX = P.sum(dim=1)
    PY = P.sum(dim=0)

    def xytoT(x, y):
        T = torch.outer(x.exp(), y.exp()) * P
        return T / T.sum()

    def inner(x, y):
        T  = xytoT(x, y)
        DT = KL(T, P)
        TX, TY = T.sum(axis=1), T.sum(axis=0)
        DX, DY = KL(TX, PX), KL(TY, PY)
        #return DT/(DX/alpha + DY/beta)
        return torch.log(DT) - torch.log(DX / alpha + DY / beta)

    #x = torch.randn(n)
    #y = torch.randn(n)
    x = Dirichlet(PX).sample().log()
    y = Dirichlet(PY).sample().log()
    for it in range(its):
        x.requires_grad = True
        y.requires_grad = False
        grad, hess = hessian(lambda x: inner(x, y), x)
        with torch.no_grad():
            hess += torch.eye(n) * 1e-4
            x -= (.1 if it == 0 else 1) * torch.linalg.solve(hess, grad)

        x.requires_grad = False
        y.requires_grad = True
        grad, hess = hessian(lambda y: inner(x, y), y)
        with torch.no_grad():
            hess += torch.eye(n) * 1e-4
            y -= torch.linalg.solve(hess, grad)

        if verbose:
            #print(x)
            #print(y)
            print(it, myloss(P,xytoT(x,y),alpha,beta))

    return xytoT(x,y)


def newton10(P, a, b, its=20, verbose=True):
    n, _ = P.shape
    PX, PY = P.sum(axis=1), P.sum(axis=0)
    T = torch.randn(n, n).exp()
    for _ in range(its):
        T /= T.sum()
        DT = KL(T, P)
        TX, TY = T.sum(axis=1), T.sum(axis=0)
        DX, DY = KL(TX, PX), KL(TY, PY)
        #
        logX = (TX/PX).log() + 1
        logY = (TY/PY).log() + 1
        logT = (T/P).log() + 1

        # f''g - fg''
        g = (DX + DY) * T**(-1)
        g -= DT * (TX**(-1) + TY**(-1))


    pass

def newton11(P, a, b, its=20, verbose=True):
    n, _ = P.shape
    PX, PY = P.sum(axis=1), P.sum(axis=0)
    l = torch.ones(n)
    r = torch.ones(n)
    for _ in range(its):
        T = torch.outer(l, r) * P
        T /= T.sum()
        DT = KL(T, P)
        TX, TY = T.sum(axis=1), T.sum(axis=0)
        DX, DY = KL(TX, PX), KL(TY, PY)
        # f''g - fg''
        g = (DX + DY) * T**(-1)
        g -= DT * (TX**(-1) + TY**(-1))


    pass

