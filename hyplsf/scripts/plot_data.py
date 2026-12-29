import numpy as np
import scipy.optimize

def binary_entropy(p):
    """
    Compute the binary entropy of a probability p.
    H(p) = -p * log2(p) - (1 - p) * log2(1 - p)
    """

    # if p < 1e-8: return 0
    # if p > 1-1e-8: return 0

    return -p * np.log2(p) - (1 - p) * np.log2(1 - p)

def inverse_binary_entropy(h, tolerance=1e-10):
    """
    Compute the inverse of the binary entropy function using scipy.optimize.bise
ct.
    This function finds the probability p such that H(p) = h, for the monotonic
range [1/2, 1].
    """

    if h > 1: return 0
    if h < 0: return 0

    # Define a function to compute the difference between the entropy of p and t he target entropy h
    def entropy_diff(p):
        return binary_entropy(p) - h

    # Use scipy.optimize.bisect to find the root of entropy_diff, adjusting the bounds to [1/2, 1]
    return scipy.optimize.bisect(entropy_diff, 0, .5, xtol=tolerance)

# Vectorize the inverse_binary_entropy function for array inputs
vectorized_inverse_binary_entropy = np.vectorize(inverse_binary_entropy)

# Example usage
entropy_values = np.linspace(0, binary_entropy(0.5), 10)
inverse_entropy_results = vectorized_inverse_binary_entropy(entropy_values)
print(inverse_entropy_results)

import matplotlib.pyplot as plt
import sys
file = sys.argv[1]
x = np.load(file, allow_pickle=True)
z = np.logspace(-8, 0, 1000)
ibe = vectorized_inverse_binary_entropy
be = binary_entropy

plt.scatter(x[:, 0], x[:, 4], label='x=D_1(P|P_XP_Y)')
plt.scatter(x[:, 1], x[:, 4], label='x=D_2(P|P_XP_Y)')
#plt.scatter(x[:, 3], x[:, 4], label='D_i')
plt.scatter(x[:, 2], x[:, 4], label='x=rho^2(P)')

#for row in x:
#    if abs(row[4] - 1/2) < 1e-3:
#        print(row)

# plt.scatter(1-x[:, 3], 1-ibe(1-x[:, 0]/2), color='red', label='D_2')
# plt.scatter(1-x[:, 3], 1-ibe(1-x[:, 1]/2), label='D_1')

#plt.scatter(x[:, 1], 1-be((2-x[:, 3])/2), color='red', label='D_2')
#plt.scatter(x[:, 0], 1-be((2-x[:, 3])/2), label='D_1')
#plt.scatter(x[:, 0], x[:, 3], label='D_1 (KL)')
#plt.scatter(x[:, 2], ibe(1-x[:, 3])**2, color='orange')
#plt.plot(z, 1-be((1-z**.5/4)**.5), color='green')
#plt.plot(z, 1-be((1-z**.5/4)**.5)/2, color='green')
plt.plot(z, 1-be((1-z**.5/4)**.5), color='green')
#plt.plot(z, 1-ibe(1-z), color='green')
plt.plot(z, 1/(z+1), color='green', label='Ahlswede and Gács, 1/(x+1)')
#plt.ylim(.8,1.1)
#plt.xscale('log')
plt.legend()
plt.ylabel("Min_T D(T|P)/(D(T_X|P_X) + D(T_Y|P_Y))")
plt.xlabel("x")
plt.show()


#DT <= 1-mc/2
