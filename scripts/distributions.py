import torch
import torch.nn.functional as F
from torch.distributions import Dirichlet
import random
from scipy.stats import wasserstein_distance


def estimate_gaussian_parameters_weighted_efficient(data):
    """
    Efficiently estimates the mean and covariance of a 2D Gaussian distribution for weighted samples.
    
    :param data: A tensor of shape (n_samples, 3) where each row is (n, x_i, y_i).
    :return: mean (tensor of shape (2,)), covariance (tensor of shape (2, 2))
    """
    total_weight = torch.sum(data[:, 0])

    # Calculate weighted mean
    weighted_mean = torch.sum(data[:, 1:] * data[:, 0].unsqueeze(1), dim=0) / total_weight

    # Center the samples with the weighted mean
    centered_samples = data[:, 1:] - weighted_mean

    # Calculate weighted covariance
    weighted_covariance = torch.sum(data[:, 0].unsqueeze(1).unsqueeze(2) * torch.bmm(centered_samples.unsqueeze(2), centered_samples.unsqueeze(1)), dim=0) / total_weight

    return weighted_mean, weighted_covariance

def sparseP(s, alpha):
    crit_s = (1-alpha+2*alpha**2)/(1+2*alpha**2)
    if alpha > 0:
        assert s <= crit_s, f"s must be less than {crit_s:.3} when alpha={alpha:.3}"
    if alpha < 0:
        assert s >= crit_s, f"s must be at least {crit_s:.3} when alpha={alpha:.3}"

    # Define repeated expressions
    a1 = -1 + s
    a2 = 2 * alpha**2 * (-1 + s) + s
    a3 = -1 + alpha * (-1 + 2 * alpha * (-1 + s)) + s
    a4 = -1 + alpha + 2 * alpha**2 * (-1 + s) + s

    # Define the matrix
    P = torch.tensor([
        [(1/4) * a1 * a3, -(1/2) * a1 * a2, (1/4) * a1 * a4],
        [-(1/2) * a1 * a2, 2 * alpha**2 * a1**2 + s**2, -(1/2) * a1 * a2],
        [(1/4) * a1 * a4, -(1/2) * a1 * a2, (1/4) * a1 * a3]
    ])
    print(P)

    # Values of X and Y
    v = 1 / (1 - s)**.5
    values = torch.tensor([-v, 0, v], dtype=torch.float64)

    # Check the sum of probabilities equals 1
    assert torch.all(P >= 0)
    assert torch.isclose(P.sum(), torch.tensor(1.0), atol=1e-5)

    # Check E[XY] = alpha
    E_XY = torch.sum(P * values.unsqueeze(0) * values.unsqueeze(1))
    assert torch.isclose(E_XY, torch.tensor(alpha), atol=1e-5)

    # Check Var(X) and Var(Y) = 1
    var_X = torch.sum(P * values.unsqueeze(0)**2) - torch.sum(P * values.unsqueeze(0))**2
    var_Y = torch.sum(P * values.unsqueeze(1)**2) - torch.sum(P * values.unsqueeze(1))**2
    assert torch.isclose(var_X, torch.tensor(1.0), atol=1e-5)
    assert torch.isclose(var_Y, torch.tensor(1.0), atol=1e-5)

    # Check P[X=0] and P[Y=0] = s
    P_X_0 = P[1, :].sum()
    P_Y_0 = P[:, 1].sum()
    assert torch.isclose(P_X_0, torch.tensor(s), atol=1e-5)
    assert torch.isclose(P_Y_0, torch.tensor(s), atol=1e-5)

    # Check E[X^2 Y] = 0 and E[X^3] = 0
    E_X2Y = torch.sum(P * values.unsqueeze(0)**2 * values.unsqueeze(1))
    E_X3 = torch.sum(P * values.unsqueeze(0)**3)
    assert torch.isclose(E_X2Y, torch.tensor(0.0), atol=1e-5)
    assert torch.isclose(E_X3, torch.tensor(0.0), atol=1e-5)

    # Check E[X^2Y^2] = 1 + 2*alpha^2, matching the Gaussian
    # Note that E[X^4] = 3 (like the Gaussian) is not possible.
    E_X2Y2 = torch.sum(P * values.unsqueeze(0)**2 * values.unsqueeze(1)**2)
    assert torch.isclose(E_X2Y2, torch.tensor(1 + 2*alpha**2), atol=1e-5)

    return P

def discrete_gaussian(n, alpha, size=1., mu=0):
    from torch.distributions.multivariate_normal import MultivariateNormal
    mvn = MultivariateNormal(torch.tensor([0,0]), torch.tensor([[1,alpha],[alpha,1]]))
    xs = torch.linspace(-size, size, n)
    xys = torch.cartesian_prod(xs, xs) + mu
    P = torch.exp(mvn.log_prob(xys))
    P /= P.sum()
    return P.reshape(n, n)


def randomP(n, alpha=1):
    return Dirichlet(alpha * torch.ones(n*n)).sample().reshape(n, n)

def randomS(n, alpha=1):
    P = torch.exp(torch.randn(n, n) / alpha)
    return P / P.sum()

def sample_sparse(n, k):
    P = torch.zeros(n, n)
    for _ in range(k):
        i = random.randrange(n)
        j = random.randrange(n)
        P[i, j] += 1
    P += .01
    P /= P.sum()
    return P

def chi_squared_divergence(P, Q):
    return ((P - Q)**2 / Q).sum()


def mutual_information(P, a=1):
    # Some measures here: https://murphylab.web.cmu.edu/publications/boland/boland_node26.html
    PX = P.sum(1)
    PY = P.sum(0)
    PXPY = torch.outer(PX, PY)
    if a == 1:
        # alpha = 1 is KL-Divergence
        # Note the order is F.kl_div is flipped compared to normal KL-Divergence
        return F.kl_div(PXPY.flatten().log(), P.flatten(), reduction='sum')
    if a == 'inf':
        # alpha = inf is the log of the maximum ratio of the probabilities
        # return torch.log(torch.max(P / PXPY))
        return torch.max(torch.log(P) - torch.log(PXPY))
    if a == 'wasser':
        return wasserstein_distance(P.flatten(), PXPY)
    return 1/(a-1) * torch.log((P**a / (PXPY)**(a-1)).sum())

def max_correlation(P, cheap_svd=False, return_vectors=False):
    """ Returns the "Max correlation", defined as
        the largest value of E[f(X)g(Y)]
        given E[f(X)] = 0 and E[g(Y)] = 0
          and E[f^2(X)] = E[g^2(Y)] = 1.

    This is also known as
    ρ_m(X; Y) := max (f(X),g(Y))∈S E[f(X)g(Y)],

          """
    PY = P.sum(0)
    PX = P.sum(1)
    Q = P / torch.outer(PX, PY) ** .5
    # If you want to know f and g, you can do
    if P.shape[0] < 10 or not cheap_svd:
        U, S, Vh = torch.linalg.svd(Q)
    else:
        # Use Tropp's algorithm
        U, S, V = torch.svd_lowrank(Q, q=10)
        Vh = V.T
    f = U[:, 1] / PX**.5
    g = Vh[1] / PY**.5
    # Test that the norms and expectation works
    # torch.testing.assert_close(f @ PX, torch.tensor(0.))
    # torch.testing.assert_close(g @ PY, torch.tensor(0.))
    # torch.testing.assert_close(f**2 @ PX, torch.tensor(1.))
    # torch.testing.assert_close(g**2 @ PY, torch.tensor(1.))
    c = f @ P @ g
    if return_vectors:
        #print('UV', U[:, 1], Vh[1])
        return c, (f, g)
        #return c, (g, f)
        #return c, (U[:, 1], Vh[1])
    return c

def max_correlation2(P, m=10000):
    """ Same, but empirical, for testing. """
    d, _ = P.shape
    PY = P.sum(0)
    PX = P.sum(1)
    x = torch.randn(m, d)
    y = torch.randn(m, d)
    # Normalize
    x -= (x @ PX)[:, None]
    y -= (y @ PY)[:, None]
    x /= (x**2 @ PX)[:, None].sqrt()
    y /= (y**2 @ PY)[:, None].sqrt()
    # Test normalization
    torch.testing.assert_close(x @ PX, torch.zeros(m))
    torch.testing.assert_close(y @ PY, torch.zeros(m))
    torch.testing.assert_close(x**2 @ PX, torch.ones(m))
    torch.testing.assert_close(y**2 @ PY, torch.ones(m))
    # Extract vectors
    i = (x @ P @ y.T).argmax()
    f, g = x[i // m], y[i % m]
    print(f, g)
    print(f @ P @ g)
    return (x @ P @ y.T).max()

def main():
    torch.set_default_dtype(torch.float64)
    torch.manual_seed(42)
    P = randomP(30, 1)
    print(max_correlation(P))
    print(max_correlation(P, cheap_svd=True))
    print()
    print(max_correlation2(P))

if __name__ == '__main__':
    main()
