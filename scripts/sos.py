import numpy as np
from scipy.optimize import minimize
from cvxpy import Variable, Minimize, Problem, sum_squares

# Pade approximant
def pade_approximant(m):
    a = [1]
    b = [np.log(2) - 1] 
    for k in range(1,m+1):
        a.append((k-1)**2 * a[-1])
        b.append((1/(k+1)) * (np.log(k+1) - sum(b[:k])))
    num = np.polymul(a, [1, -1])
    den = np.poly1d(a)
    return (num, den)

# Construct SOS polynomials 
def construct_p_i(pi_i, m):
    num, den = pade_approximant(m)
    return sum_squares(den(Variable())*pi_i - num(1/Variable()))

def construct_q_j(pi_j, m):
    num, den = pade_approximant(m) 
    return sum_squares(den(Variable()) - num(Variable())*pi_j)

# SDP upper bound
def sdp_upper_bound(W, pi, m, d):
    n = len(pi)
    n_prime = W.shape[1]
    
    p = []
    q = []
    for i in range(n):
        p.append(construct_p_i(pi[i], m))
    for j in range(n_prime):
        q.append(construct_q_j(W[:,j]@pi, m))

    x = Variable(n)
    y = Variable(n_prime)
    P = sum(pi[i]*p[i](x[i]) for i in range(n))
    Q = sum((W[:,j]@pi)*q[j](y[j]) for j in range(n_prime))
    
    delta = Variable()
    obj = Minimize(delta)
    constraints = [delta*P - Q >= 0]
    prob = Problem(obj, constraints)
    
    prob.solve()
    return delta.value

# Local optimization lower bound 
def local_opt(W, pi, delta):
    n = len(pi)
    
    def f(x):
        y = W.T @ x
        H_x = -x@np.log(x)
        H_y = -y@np.log(y)
        return delta*H_x - H_y 
    
    def grad_f(x):
        y = W.T @ x
        pi_x = x / x.sum()
        pi_y = y / y.sum()
        
        g_x = -np.log(pi_x) + np.log(pi_x).sum()*pi_x
        g_y = -np.log(pi_y) + np.log(pi_y).sum()*pi_y
        return delta*g_x - W @ g_y

    x0 = np.ones(n) / n
    res = minimize(f, x0, jac=grad_f)
    return -res.fun

pi = np.array([0.2, 0.3, 0.4, 0.1], dtype=np.float64)

W = np.array([[0.1, 0.2, 0.3, 0.4],  
              [0.3, 0.1, 0.2, 0.4],
              [0.1, 0.3, 0.1, 0.5]])
m = 4
d = 4

delta_ub = sdp_upper_bound(W, pi, m, d)
delta_lb = local_opt(W, pi, delta_ub)

print("UB:", delta_ub)
print("LB:", delta_lb)
