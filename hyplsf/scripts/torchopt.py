import torch
import torch.nn as nn
import torch.nn.functional as F
from torch.optim import Adam, SGD, LBFGS
from tqdm import tqdm
import random
import time
from distributions import *
from manual_grad import HCLoss
import numpy as np
from tqdm.contrib.concurrent import process_map
import math
from boyd import boyd, boyd2, fancy_boyd, one_sided_binary_search, ose
from newton import newton0, newton1, newton2, newton3
from collections import defaultdict


def findT(P, alpha, beta, rank1=True, its=2e5, verbose=False):
    """ Find the T that minimizes alpha * rho_q + beta * rho_u. """
    n, _ = P.shape
    logP = torch.log(P)
    PX = P.sum(axis=1)
    PY = P.sum(axis=0)
    logPX = torch.log(PX)
    logPY = torch.log(PY)


    # TODO, initialize with argmax?
    if rank1:
        logTX = torch.randn_like(logPX, requires_grad=True)
        logTY = torch.randn_like(logPY, requires_grad=True)
        with torch.no_grad():
            try:
                # This is based on the best solution to the l=2 problem.
                Q = P / torch.outer(PX, PY) ** .5
                U, S, Vh = torch.linalg.svd(Q)
                # Usign the second eigen value trick
                f = U[:, 1] / PX**.5
                g = Vh[1] / PY**.5
                logTX[:] = f
                logTY[:] = g
                #logTX[:] = torch.log(F.softplus(f))
                #logTY[:] = torch.log(F.softplus(g))
                #logTX[:] = torch.log(f ** 2)
                #logTY[:] = torch.log(g ** 2)
            except torch._C._LinAlgError:
                # The algorithm failed to converge because the input matrix is ill-conditioned or has too many repeated singular values (error code: 2).
                pass
        modules = [logTX, logTY]
    else:
        logT = torch.randn_like(P, requires_grad=True)
        modules = [logT]

    #print("Initial")
    #print(torch.softmax(logTX, 0))
    #print(torch.softmax(logTY, 0))

    opt = Adam(modules)

    oldloss = 10**10
    pb = tqdm(range(int(its))) if verbose else range(int(its))
    for i in pb:
        opt.zero_grad()

        if rank1:
            logloss = HCLoss.apply(P, alpha, beta, logTX, logTY)
            T = P * torch.outer(torch.exp(logTX), torch.exp(logTY))
            T /= T.sum()
        else:
            T = torch.softmax(logT.flatten(), dim=0).reshape(n, n)
            DTP = F.kl_div(logP.flatten(), T.flatten(), reduction='sum')
            DX = F.kl_div(logPX, T.sum(dim=1), reduction='sum')
            DY = F.kl_div(logPY, T.sum(dim=0), reduction='sum')
            logloss = torch.log(DTP) - torch.log(DX / alpha + DY / beta)

        loss = torch.exp(logloss).detach()
        if verbose and (i % 1000 == 0 or i + 1 == its):
            DTP = F.kl_div(logP.flatten(), T.flatten(), reduction='sum')
            DX = F.kl_div(logPX, T.sum(dim=1), reduction='sum')
            DY = F.kl_div(logPY, T.sum(dim=0), reduction='sum')
            r1 = (DTP - DX) / DY
            r2 = (DTP - DY) / DY
            tqdm.write(f"{i}, loss: {loss:.3}, r1: {r1:.3}, r2: {r2:.3}, DTP: {DTP:.3}, DX: {DX:.3}, DY: {DY:.3}")

        logloss.backward()
        opt.step()

        # If we are falling into the "hole" that is T = P, a few Boyd
        # iterations can help a lot.
        if i % 1000 == 0:
            with torch.no_grad():
                z = loss.detach()
                score, T1 = fancy_boyd(P, alpha / z, beta / z)
                if (nl := myloss(P, T1, alpha, beta)) < z:
                    if verbose:
                        tqdm.write(f"Boyd, better, new loss = {nl:.3}")
                    if rank1:
                        f = (T1 / P).sum(1)
                        g = (T1 / P).sum(0)
                        logTX[:] = torch.log(f)
                        logTY[:] = torch.log(g)
                    else:
                        logT[:] = torch.log(T1)

            if loss > oldloss - 1e-6:
                if verbose:
                    print(f"No more improvement at {loss=:.3}. Stopping early.")
                break
        oldloss = loss

    #print("Final")
    #print(torch.softmax(logTX, 0))
    #print(torch.softmax(logTY, 0))

    return loss.detach(), T.detach()

def findS(P, alpha, beta, rank1=True, its=2e5, verbose=False):
    n, _ = P.shape
    logP = torch.log(P)
    PX = P.sum(axis=1)
    PY = P.sum(axis=0)
    logPX = torch.log(PX)
    logPY = torch.log(PY)

    logTX = torch.randn_like(logPX, requires_grad=True)
    logTY = torch.randn_like(logPY, requires_grad=True)
    with torch.no_grad():
        # This is based on the best solution to the l=2 problem.
        Q = P / torch.outer(PX, PY)
        try:
            U, S, Vh = torch.linalg.svd(Q)
            logTX[:] = torch.log(torch.abs(U[:, 0]))
            logTY[:] = torch.log(torch.abs(Vh[0]))
        except torch._C._LinAlgError:
            # The algorithm failed to converge because the input matrix is ill-conditioned or has too many repeated singular values (error code: 2).
            pass
    modules = [logTX, logTY]

    opt = Adam(modules)

    oldloss = 10**10
    pb = tqdm(range(int(its))) if verbose else range(int(its))
    for i in pb:
        opt.zero_grad()

        T = torch.outer(logTX.exp(), logTY.exp()) * P
        T = T / T.sum()
        TX = T.sum(dim=1)
        TY = T.sum(dim=0)
        DX = F.kl_div(logPX, TX, reduction='sum')
        DY = F.kl_div(logPY, TY, reduction='sum')
        loss = - DX / DY
        #logloss = DX.log() / alpha - DY.log() / beta
        #logloss = logloss - 1e-2 * torch.abs(PY-TY).log().sum()
        loss = loss - 1e-1 * torch.abs(PY-TY).log().sum()

        #loss = torch.exp(logloss).detach()
        if verbose and (i % 100 == 0 or i + 1 == its):
            DTP = F.kl_div(logP.flatten(), T.flatten(), reduction='sum')
            DX = F.kl_div(logPX, TX, reduction='sum')
            DY = F.kl_div(logPY, TY, reduction='sum')
            r1 = (DTP - DX) / DY
            r2 = (DTP - DY) / DY
            APYTY = torch.abs(PY-TY).sum()
            tqdm.write(f"{i}, loss: {loss:.3}, r1: {r1:.3}, r2: {r2:.3}, DTP: {DTP:.3}, DX: {DX:.3}, DY: {DY:.3}, APYTY: {APYTY}")

        #logloss.backward()
        loss.backward()
        opt.step()


    return loss.detach(), T.detach()


def findH(P, alpha, beta, its=2e5, verbose=False):
    """ Find the T that minimizes alpha * rho_q + beta * rho_u. """
    n, _ = P.shape
    logP = torch.log(P)
    PX = P.sum(axis=1)
    PY = P.sum(axis=0)
    logPX = torch.log(PX)
    logPY = torch.log(PY)

    logTX = torch.randn_like(logPX, requires_grad=True)
    logTY = torch.randn_like(logPY, requires_grad=True)
    with torch.no_grad():
        Q = P / torch.outer(PX, PY) ** .5
        U, S, Vh = torch.linalg.svd(Q)
        f = U[:, 1] / PX**.5
        g = Vh[1] / PY**.5
        #logTX[:] = torch.log(F.softplus(f))
        #logTY[:] = torch.log(F.softplus(g))
        logTX[:] = f
        logTY[:] = g
        #logTX[:] = (f ** 2).log()
        #logTY[:] = (g ** 2).log()
    modules = [logTX, logTY]

    opt = Adam(modules)

    oldloss = 10**10
    pb = tqdm(range(int(its))) if verbose else range(int(its))
    for i in pb:
        opt.zero_grad()

        T = P * torch.outer(torch.exp(logTX), torch.exp(logTY))
        T = T / T.sum()

        DTP = chi_squared_divergence(P, T)
        DX = chi_squared_divergence(PX, T.sum(dim=1))
        DY = chi_squared_divergence(PY, T.sum(dim=0))

        logloss = torch.log(DTP) - torch.log(DX / alpha + DY / beta)

        loss = torch.exp(logloss).detach()
        if verbose and (i % 1000 == 0 or i + 1 == its):
            DTP = F.kl_div(logP.flatten(), T.flatten(), reduction='sum')
            DX = F.kl_div(logPX, T.sum(dim=1), reduction='sum')
            DY = F.kl_div(logPY, T.sum(dim=0), reduction='sum')
            r1 = (DTP - DX) / DY
            r2 = (DTP - DY) / DY
            tqdm.write(f"{i}, loss: {loss:.3}, r1: {r1:.3}, r2: {r2:.3}, DTP: {DTP:.3}, DX: {DX:.3}, DY: {DY:.3}")

        logloss.backward()
        opt.step()

        # If we are falling into the "hole" that is T = P, a few Boyd
        # iterations can help a lot.
        if False and i % 1000 == 0:
            with torch.no_grad():
                z = myloss(P, T, alpha, beta).detach()
                score, T1 = fancy_boyd(P, alpha / z, beta / z)
                if (nl := myloss(P, T1, alpha, beta)) < z:
                    if verbose:
                        tqdm.write(f"Boyd, better, new loss = {nl:.3}")
                    f = (T1 / P).sum(1)
                    g = (T1 / P).sum(0)
                    logTX[:] = torch.log(f)
                    logTY[:] = torch.log(g)

        if loss > oldloss - 1e-6:
            if verbose:
                print(f"No more improvement at {loss=:.3}. Stopping early.")
            break
        oldloss = loss

    return loss.detach(), T.detach()



def calcRho(P, T):
    PX = P.sum(dim=1)
    PY = P.sum(dim=0)
    TX = T.sum(dim=1)
    TY = T.sum(dim=0)
    D1 = F.kl_div(torch.log(P).flatten(), T.flatten(), reduction='sum')
    DX = F.kl_div(torch.log(PX), TX, reduction='sum')  # D(T_X | P_X)
    DY = F.kl_div(torch.log(PY), TY, reduction='sum')  # D(T_Y | P_Y)
    return (D1 - DX) / DY, (D1 - DY) / DY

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



def main():
    torch.set_default_dtype(torch.float64)
    torch.manual_seed(43)
    random.seed(43)

    alpha, beta = 1., 1.
    hoelder = 1/alpha + 1/beta
    alpha, beta = alpha*hoelder, beta*hoelder
    assert alpha > 1 and beta > 1 and 1/alpha + 1/beta == 1
    print(alpha, beta)

    n = 3
    #P = sparseP(.69, .4)
    #P = torch.tensor([[.49, 0.01], [0.01, .49]])
    #P = torch.tensor([[.49, 0.01], [0.01, .49]])
    P = randomS(n, 1/2)
    #P = randomP(n, 1/3)
    #P = randomP(n, 1/3)
    #P = discrete_gaussian(n, .8, size=3)
    #P = sample_sparse(3, 5)
    if n < 10:
        print(f"Using P matrix:")
        print(P.round(decimals=3))
    print(f"Mutual information: {mutual_information(P):.3}")
    print(f"Mutual information, 2: {mutual_information(P, a=2):.3}")
    print(f"Mutual information, inf: {mutual_information(P, a='inf'):.3}")
    print(f"Max correlation: {max_correlation(P):.3}")

    r2 = max_correlation(P) ** 2  # (x a - 1)(x b - 1) = r^2
    d = (alpha-beta)**2 + 4*alpha*beta*r2
    AG = (alpha + beta + d.sqrt())/(2*alpha*beta)
    print(f"Ahlswede and Gacs: {1/AG:.3}")

    #for shift in torch.linspace(0, 1, 100)[1:]:
    #    T = discrete_gaussian(n, .8, size=3, mu=torch.tensor([shift,shift]))
    #    rq, ru = calcRho(P, T)
    #    print(f"Shifted by ({shift:.3},{shift:.3}) {rq=:.3}, {ru=:.3}, {myloss(P,T,alpha,beta)=:.3}")

    PX = P.sum(dim=1)
    PY = P.sum(dim=0)
    #U, S, Vh = torch.linalg.svd(torch.log(P) - torch.log(torch.outer(PX, PY)))
    U, S, Vh = torch.linalg.svd(torch.log(P))
    T = torch.exp(torch.outer(U[:, 0], Vh[0]) * S[0]) * P
    T /= T.sum()
    rq, ru = calcRho(P, T)
    print(f"SVD {rq=:.4}, {ru=:.4}, {myloss(P,T,alpha,beta)=:.4}")

    # The weird thing about this is I don't think there's a guarantee
    # that the result will be positive...
    Q = P / torch.outer(PX, PY)
    U, S, Vh = torch.linalg.svd(Q)
    T = torch.abs(torch.outer(U[:, 0], Vh[0])) * P
    assert torch.all(T >= 0)
    T /= T.sum()
    rq, ru = calcRho(P, T)
    print(f"SVD 2 {rq=:.4}, {ru=:.4}, {myloss(P,T,alpha,beta)=:.4}")

    T = torch.abs(torch.outer(U[:, 1], Vh[1])) * P
    T /= T.sum()
    rq, ru = calcRho(P, T)
    print(f"SVD 2.5 {rq=:.4}, {ru=:.4}, {myloss(P,T,alpha,beta)=:.4}")

    Q = P / torch.outer(PX, PY) ** .5
    U, S, Vh = torch.linalg.svd(Q)
    f = U[:, 1] / PX**.5
    g = Vh[1] / PY**.5
    # Checking 2-norms are close to 1 (and equal) and means are 0
    assert torch.isclose(f**2 @ PX, g**2 @ PY)
    assert torch.isclose(f @ PX, g @ PY)
    T = (torch.outer(f, g))**2 * P
    T /= T.sum()
    rq, ru = calcRho(P, T)
    print(f"SVD 3 square {rq=:.4}, {ru=:.4}, {myloss(P,T,alpha,beta)=:.4}")

    T = torch.outer(torch.relu(f), torch.relu(g)) * P
    T /= T.sum()
    rq, ru = calcRho(P, T)
    print(f"SVD 3 relu {rq=:.4}, {ru=:.4}, {myloss(P,T,alpha,beta)=:.4}")

    T = torch.outer(F.softplus(f), F.softplus(g)) * P
    T /= T.sum()
    rq, ru = calcRho(P, T)
    print(f"SVD 3 softplus {rq=:.4}, {ru=:.4}, {myloss(P,T,alpha,beta)=:.4}")

    T = torch.outer(f.exp(), g.exp()) * P
    T /= T.sum()
    rq, ru = calcRho(P, T)
    print(f"SVD 3 exp {rq=:.4}, {ru=:.4}, {myloss(P,T,alpha,beta)=:.4}")

    T = P + torch.ones(n, n) * 1e-8
    T /= T.sum()
    # assert torch.allclose(T, P)
    rq, ru = calcRho(P, T)
    l1 = n**2 / (n / alpha + n / beta)
    l2 = (1/P).sum() / ((1/PX).sum() / alpha + (1/PY).sum() / beta)
    print(f"T~=P {rq=:.4}, {ru=:.4}, {myloss(P,T,alpha,beta)=:.4}, {l1=} {l2=}")

    T = torch.zeros_like(P).flatten()
    T[Q.argmax()] = 1
    T = T.reshape(n, n)
    rq, ru = calcRho(P, T)
    print(f"ArgMax 2 {rq=:.4}, {ru=:.4}, {myloss(P,T,alpha,beta)=:.4}")

    T, _ = boyd2(P, alpha, beta)
    rq, ru = calcRho(P, T)
    print(f"Boyd2 2 {rq=:.4}, {ru=:.4}, {myloss(P,T,alpha,beta)=:.4}")

    # Seeded with Ahlswede-Gacs
    T, _ = boyd2(P, alpha, beta, verbose=False, reps=1, ag=True)
    rq, ru = calcRho(P, T)
    print(f"Boyd2 2.5 {rq=:.4}, {ru=:.4}, {myloss(P,T,alpha,beta)=:.4}")

    # T = newton0(P, alpha, beta, verbose=True)
    # rq, ru = calcRho(P, T)
    # print(f"Newton 0 {rq=:.3}, {ru=:.3}, {myloss(P,T,alpha,beta)=:.3}")

    # T = newton1(P, alpha, beta, verbose=True)
    # rq, ru = calcRho(P, T)
    # print(f"Newton 1 {rq=:.3}, {ru=:.3}, {myloss(P,T,alpha,beta)=:.3}")

    # T = newton2(P, alpha, beta, verbose=True)
    # rq, ru = calcRho(P, T)
    # print(f"Newton 2 {rq=:.3}, {ru=:.3}, {myloss(P,T,alpha,beta)=:.3}")

    # T = newton3(P, alpha, beta, verbose=True)
    # rq, ru = calcRho(P, T)
    # print(f"Newton 3 {rq=:.3}, {ru=:.3}, {myloss(P,T,alpha,beta)=:.3}")

    # Using a surrogate divergence (chi-squared)
    # z, T = findH(P, alpha, beta, its=1e4, verbose=True)
    # rq, ru = calcRho(P, T)
    # print(f"Chi-Squared {rq=:.3}, {ru=:.3}, {myloss(P,T,alpha,beta)=:.3}")
    # print()

    # We optimize z <= DTP/(1/alpha * DQ + 1/beta * DU)
    # z/alpha DQ + z/beta DU <= DTP
    # => r = alpha/z  and  s = beta/z

    start = time.time()
    z, T = findT(P, alpha, beta, rank1=True, its=1e4, verbose=True)
    print(f"Found T matrix in {time.time()-start:.2} seconds:")
    # print(T.round(decimals=3))
    print(f"{T.sum()=:.4}")
    rq, ru = calcRho(P, T)
    print(f"{rq=:.4}, {ru=:.4}, {myloss(P,T,alpha,beta)=:.4}")
    print()

    #return

    # r = (alpha + beta) / (z + beta)
    # s = (alpha + beta) / alpha
    r = alpha / z
    s = beta / z
    print(f"Running Boyd with {r=:.5}, {s=:.5}")
    updated_rs = False
    score, T1 = fancy_boyd(P, r, s, verbose=True)
    # print(f"Boyd found the T matrix:")
    # print(T1.round(decimals=3))
    print(f"With score {score:.5}, sum {T1.sum():.4}")
    rq, ru = calcRho(P, T1)
    print(f"{rq=:.4}, {ru=:.4}, {myloss(P,T1,alpha,beta)=:.4}")
    print()

    print(f"Running OSE")
    score, T3 = ose(P, r, s, alpha, beta)
    print(f"With score {score:.5}, sum {T3.sum():.4}")
    rq, ru = calcRho(P, T3)
    print(f"{rq=:.4}, {ru=:.4}, {myloss(P,T3,alpha,beta)=:.4}")
    print()

    start = time.time()
    m = one_sided_binary_search(P, alpha, beta)
    print(f"One sided binary search gave z={1/m:.5}")
    r = alpha * m
    s = beta * m
    print(f"Running Boyd with {r=:.5}, {s=:.5}")
    score, T2 = fancy_boyd(P, r, s, verbose=False)
    print(f"Boyd found the T matrix in {time.time()-start:.2} seconds:")
    # print(T2.round(decimals=3))
    print(f"With score {score:.5}, sum {T2.sum():.4}")
    rq, ru = calcRho(P, T2)
    print(f"{rq=:.4}, {ru=:.4}, {myloss(P,T2,alpha,beta)=:.4}")

    return

    # Plotting the matrices
    import matplotlib.pyplot as plt

    fig, axs = plt.subplots(2, 2, figsize=(10, 10))  # 1 row, 3 columns of subplots

    mats = [P, T, T1, T2]
    titles = ["P", "T", "T1", "T2"]
    allaxs = [ax for row in axs for ax in row]
    size = 3

    for ax, matrix, title in zip(allaxs, mats, titles):
        im = ax.imshow(matrix, cmap='viridis', extent=[-size, size, -size, size])

        xs = torch.linspace(-size, size, n)
        data = torch.cat([matrix.reshape(-1, 1), torch.cartesian_prod(xs, xs)], dim=1)
        mean, covar = estimate_gaussian_parameters_weighted_efficient(data)
        rq, ru = calcRho(P, matrix)
        ax.set_title(f"{title}, {rq=:.3}, {ru=:.3}\n mu={mean},\n Sigma={covar}")

        ax.set_xlim(-size, size)
        ax.set_ylim(-size, size)

    plt.show()

def osb(P, alpha, beta):
    m = one_sided_binary_search(P, alpha, beta)
    socre, T = fancy_boyd(P, alpha * m, beta * m, verbose=False)
    return T

def test_many():
    torch.set_default_dtype(torch.float64)

    def ag(P, alpha, beta, fun):
        PX = P.sum(dim=1)
        PY = P.sum(dim=0)
        Q = P / torch.outer(PX, PY) ** .5
        U, S, Vh = torch.linalg.svd(Q)
        f = fun(U[:, 1] / PX**.5)
        g = fun(Vh[1] / PY**.5)
        T = (torch.outer(f, g))**2 * P
        T /= T.sum()
        return T

    def argmax(P, alpha, beta, normalize=False):
        T = torch.zeros_like(P).flatten()
        if normalize:
            PX = P.sum(dim=1)
            PY = P.sum(dim=0)
            P = P / torch.outer(PX, PY) ** .5
        T[P.argmax()] = 1
        T = T.reshape(n, n)
        return T

    # Method               Mean Loss  Median Loss  Max Loss   Min Loss   Avg Time (s) Runs  Wins  Avg Rank
    # SGD 10k              0.6679     0.5654       0.9603     0.5169     0.4761       10    9     1.3000
    # Binary Search Boyd   0.6680     0.5654       0.9604     0.5169     2.1041       10    9     3.1000
    # SGD 1k               0.6685     0.5678       0.9603     0.5169     0.2530       10    8     2.4000
    # SGD 100              0.6698     0.5690       0.9618     0.5170     0.1743       10    5     5.3000
    # Boyd2 + AG           0.6712     0.5771       0.9605     0.5169     0.0023       10    8     4.5000
    # Boyd2 + OSE          0.6773     0.5636       1.0452     0.5232     0.0340       10    3     5.5000
    # AG + softplus        0.6867     0.5842       0.9668     0.5189     0.0002       10    0     6.9000
    # AG + exp             0.6974     0.5966       0.9688     0.5261     0.0001       10    0     8.6000
    # AG + relu            0.6988     0.5968       0.9707     0.5210     0.0001       10    0     8.8000
    # Argmax, normalize    0.7063     0.6483       0.9709     0.5284     0.0000       10    0     10.5000
    # AG + square          0.7237     0.6023       1.0401     0.5270     0.0001       10    0     10.5000
    # Argmax               0.7617     0.7503       0.9709     0.5882     0.0000       10    0     10.6000

    methods = [
        ("Boyd2 + OSE", lambda P, a, b: boyd2(P, a, b)[0]),
        ("Boyd2 + AG", lambda P, a, b: boyd2(P, a, b, reps=1, ag=True)[0]),
        ("SGD 100", lambda P, a, b: findT(P, a, b, rank1=True, its=1e2)[1]),
        ("SGD 1k", lambda P, a, b: findT(P, a, b, rank1=True, its=1e3)[1]),
        ("SGD 10k", lambda P, a, b: findT(P, a, b, rank1=True, its=1e4)[1]),
        ("Binary Search Boyd", osb),
        ("AG + exp", lambda P, a, b: ag(P, a, b, torch.exp)),
        ("AG + softplus", lambda P, a, b: ag(P, a, b, F.softplus)),
        ("AG + relu", lambda P, a, b: ag(P, a, b, torch.relu)),
        ("AG + square", lambda P, a, b: ag(P, a, b, torch.square)),
        ("Argmax", argmax),
        ("Argmax, normalize", lambda P, a, b: argmax(P, a, b, normalize=True)),
    ]

    alpha = beta = 1
    data = defaultdict(lambda: {'losses': [], 'times': [], 'smallest_loss_count': 0, 'rankings': []})
    smallest_losses = []

    for _ in tqdm(range(10)):
        n = random.choice(range(2, 10))
        s = random.choice(torch.logspace(-1, 1, 100))
        P = randomP(n, s)
        round_results = {}

        for name, f in methods:
            print("Running", name)
            start = time.time()
            T = f(P, alpha, beta)
            elapsed = time.time() - start
            l = myloss(P, T, alpha, beta)
            round_results[name] = (l, elapsed)
        
        # Determine rankings based on loss
        ranked_methods = sorted(round_results.keys(), key=lambda name: round_results[name][0])
        for rank, name in enumerate(ranked_methods):
            data[name]['losses'].append(round_results[name][0])
            data[name]['times'].append(round_results[name][1])
            data[name]['rankings'].append(rank + 1)  # rank starts from 1
            if round_results[name][0] <= min(round_results.values())[0] + 1e-3:
                data[name]['smallest_loss_count'] += 1

    # Function to compute various statistical metrics
    def compute_stats(values):
        tensor_values = torch.tensor(values)
        return {
            'mean': torch.mean(tensor_values).item(),
            'median': torch.median(tensor_values).item(),
            'std_dev': torch.std(tensor_values).item(),
            'max': torch.max(tensor_values).item(),
            'min': torch.min(tensor_values).item(),
            'quartiles': torch.quantile(tensor_values, torch.tensor([0.25, 0.5, 0.75])).tolist()
        }

    # Preparing the extended summary
    extended_summary = {method: {**compute_stats(info['losses']), 'average_time': torch.mean(torch.tensor(info['times'])).item(), 
                                'runs': len(info['losses']), 'smallest_loss_count': info['smallest_loss_count'], 
                                'average_ranking': torch.mean(torch.tensor(info['rankings'], dtype=torch.float)).item()}
                        for method, info in data.items()}

    # Printing the extended summary
    print(f"{'Method':<20} {'Mean Loss':<10} {'Median Loss':<12} {'Std Dev':<10} {'Max Loss':<10} {'Min Loss':<10} {'25%':<10} {'50%':<10} {'75%':<10} {'Avg Time (s)':<12} {'Runs':<5} {'Wins':<5} {'Avg Rank':<10}")
    for method, stats in sorted(extended_summary.items(), key=lambda x: x[1]['mean']):
        print(f"{method:<20} {stats['mean']:<10.4f} {stats['median']:<12.4f} {stats['std_dev']:<10.4f} {stats['max']:<10.4f} {stats['min']:<10.4f} {stats['quartiles'][0]:<10.4f} {stats['quartiles'][1]:<10.4f} {stats['quartiles'][2]:<10.4f} {stats['average_time']:<12.4f} {stats['runs']:<5} {stats['smallest_loss_count']:<5} {stats['average_ranking']:<10.4f}")


def scatter():
    alpha = 2
    ms, zs = [], []
    for _ in tqdm(range(1000)):
        P = randomS(2, 1)
        m = alpha_mutual_information(P, a=alpha)
        z, _T = findT(P, 1, 1, rank1=True, its=4e3)
        tqdm.write(f"{m=}, {z=}")
        ms.append(m)
        zs.append(z)

    import matplotlib.pyplot as plt
    plt.scatter(ms, zs)

    xs = torch.linspace(0, 1/2, 100)
    plt.plot(xs, 1-xs)

    plt.xlabel(f"Mutual Information, alpha={alpha}")
    plt.ylabel("Min_T D(T|P)/(D(T_X|P_X) + D(T_Y|P_Y))")
    plt.show()

def scatterS_work(_):
    P = randomP(3, 1)
    m = alpha_mutual_information(P, a=1)
    z, _T = findS(P, 1, 1, rank1=True, its=4e3)
    return (m, z)

def scatterS():

    P = randomP(3, 1)
    m = alpha_mutual_information(P, a=1)
    z, _ = findS(P, 1, 1, its=4e3, verbose=True)

    # import matplotlib.pyplot as plt
    # data = process_map(scatterS_work, range(1000), max_workers=20)
    # ms, zs = zip(*data)
    # plt.scatter(ms, zs)

    # plt.xlabel(f"Mutual Information, alpha=1, 2")
    # plt.ylabel("Min_T D(T|P)/(D(T_X|P_X) + D(T_Y|P_Y))")
    # plt.show()


n = 2
def work(_):
    #alpha = random.choice([.1, .5, 1, 2, 5, 10])
    #alpha = random.choice(torch.logspace(-2, 2, 100))
    alpha = random.choice(torch.logspace(-1, 1, 100))
    P = randomP(n, alpha)
    m1 = mutual_information(P, a=1)
    m2 = mutual_information(P, a=2)
    mc = max_correlation(P)
    mi = mutual_information(P, a='inf')
    # z, _T = findT(P, 1, 1, rank1=True, its=1e3)
    # z = myloss(P, boyd2(P, 1, 1), 1, 1)
    z = myloss(P, osb(P, alpha, alpha), alpha, alpha)
    # print(f"{m1=:.3}, {m2=:.3}, {mc=:.3}, {mi=:.3}, {z=:.3}")
    return (m1, m2, mc, mi, z)

def scatter2():

    data = process_map(work, range(1000), max_workers=20)
    np.array(data).dump(f"data{n}.npy")

    import matplotlib.pyplot as plt
    m1s, m2s, mcs, mis, zs = zip(*data)
    plt.scatter(m1s, zs, label="MI, alpha=1")
    plt.scatter(m2s, zs, label="MI, alpha=2")
    plt.scatter(mcs, zs, label="Max Correlation")
    # plt.scatter(mis, zs, label="MI, alpha=inf")

    plt.xlabel(f"Mutual Information, alpha=1, 2")
    plt.ylabel("Min_T D(T|P)/(D(T_X|P_X) + D(T_Y|P_Y))")
    plt.legend()
    plt.show()

if __name__ == "__main__":
    main()
    #test_many()
    #scatter()
    #scatter2()
    #scatterS()
