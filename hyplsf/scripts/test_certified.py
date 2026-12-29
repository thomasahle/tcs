#!/usr/bin/env python3
"""
Test the certified HC boundary computation and compare with boyd2.
"""
import torch
import numpy as np
import time
from certified_hc import compute_hc_boundary_certified
from boyd import boyd2

# Set random seed for reproducibility
torch.manual_seed(42)
np.random.seed(42)
torch.set_default_dtype(torch.float64)

# Generate test matrix
P = torch.tensor([[0.11, 0.09, 0.01],
                  [0.06, 0.13, 0.10],
                  [0.23, 0.00, 0.27]], dtype=torch.float64)
P = P / P.sum()

print("=" * 60)
print("Testing Certified HC Boundary Computation")
print("=" * 60)
print(f"\nTest matrix P:\n{P.numpy()}")

# Test certified method
n_points = 20
s_grid = torch.linspace(0.10, 0.90, steps=n_points)

print(f"\nTesting certified method with {n_points} s values...")
start = time.time()
r_lo, r_hi, records = compute_hc_boundary_certified(
    P, s_grid, r_lo=0.0, r_hi=0.95,
    tol=1e-3, gap_tol=5e-4, max_bisect=20,
    restarts=8, iters=400
)
cert_time = time.time() - start
r_mid = 0.5 * (r_lo + r_hi)

print(f"\nCertified method completed in {cert_time:.2f}s")
print(f"Average time per point: {cert_time/n_points*1000:.1f}ms")
print(f"Speed: {n_points/cert_time:.2f} it/s")
print(f"\nr range: [{r_mid.min():.4f}, {r_mid.max():.4f}]")
print(f"s range: [{s_grid.min():.4f}, {s_grid.max():.4f}]")

# Compare with boyd2 for same directions
print(f"\nComparing with boyd2...")
r_boyd2 = []
s_boyd2 = []

start = time.time()
for s_val in s_grid:
    # Convert to alpha, beta for boyd2
    # boyd2 expects directions in (alpha, beta) where it scales to (r,s)
    # with min(r,s) = 1
    alpha_dir = 1.0 / max(r_mid[len(r_boyd2)].item(), 0.01)
    beta_dir = 1.0 / s_val.item()

    # Normalize so min = 1
    scale = 1.0 / min(alpha_dir, beta_dir)
    alpha_dir *= scale
    beta_dir *= scale

    T, r_crit, s_crit = boyd2(P, alpha_dir, beta_dir, its=20, reps=10, return_rs=True)
    r_boyd2.append(float(r_crit))
    s_boyd2.append(float(s_crit))

boyd2_time = time.time() - start
r_boyd2 = np.array(r_boyd2)
s_boyd2 = np.array(s_boyd2)

print(f"\nBoyd2 completed in {boyd2_time:.2f}s")
print(f"Average time per point: {boyd2_time/n_points*1000:.1f}ms")
print(f"Speed: {n_points/boyd2_time:.2f} it/s")
print(f"\nr range: [{r_boyd2.min():.4f}, {r_boyd2.max():.4f}]")
print(f"s range: [{s_boyd2.min():.4f}, {s_boyd2.max():.4f}]")

# Check certificate quality
print(f"\n" + "=" * 60)
print("Certificate Analysis")
print("=" * 60)
avg_gap = np.mean([rec[0]["gap"] for rec in records])
max_gap = np.max([rec[0]["gap"] for rec in records])
avg_bracket = (r_hi - r_lo).mean().item()

print(f"Average primal-dual gap: {avg_gap:.2e}")
print(f"Maximum primal-dual gap: {max_gap:.2e}")
print(f"Average bracket width: {avg_bracket:.2e}")

# Sample a few points with their certificates
print(f"\nSample certificates (first 5 points):")
for i in range(min(5, len(records))):
    rec = records[i][0]
    print(f"  s={s_grid[i]:.3f}, r∈[{r_lo[i]:.4f}, {r_hi[i]:.4f}]: "
          f"UB={rec['UB']:.2e}, LB={rec['LB']:.2e}, gap={rec['gap']:.2e}")

print(f"\n" + "=" * 60)
print(f"Speed comparison: boyd2 is {cert_time/boyd2_time:.1f}x faster")
print("=" * 60)
