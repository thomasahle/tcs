#!/usr/bin/env python3
"""
Plot the maximal-correlation envelope μ_ρ(λ) = (1-λ)/(1-λ+λρ²)

This envelope bounds the admissible region R_P = {(λ, μ) ∈ [0, 1]² : ||T||_{1/λ→1/(1-μ)} ≤ 1}
"""

import numpy as np
import matplotlib.pyplot as plt
from pathlib import Path

PLOTS_DIR = Path(__file__).resolve().parent / "data" / "plots"

def mu_rho(lam, rho):
    """
    Maximal-correlation envelope: μ_ρ(λ) = (1-λ)/(1-λ+λρ²)

    Args:
        lam: λ parameter (scalar or array)
        rho: ρ* maximal correlation parameter (scalar)

    Returns:
        μ value(s)
    """
    return (1 - lam) / (1 - lam + lam * rho**2)

def mu_rho_derivative_at_zero(rho):
    """
    Derivative at λ=0+: μ'(0+) = -ρ²
    """
    return -rho**2

# Create figure
fig, ax = plt.subplots(figsize=(10, 8))

# λ values
lam = np.linspace(0, 1, 1000)

# Plot envelope for various ρ values
rho_values = [0.0, 0.2, 0.4, 0.6, 0.8, 0.9, 0.95, 0.99]
colors = plt.cm.viridis(np.linspace(0, 1, len(rho_values)))

for rho, color in zip(rho_values, colors):
    mu = mu_rho(lam, rho)
    label = f'ρ* = {rho:.2f}' if rho > 0 else 'ρ* = 0 (independent)'
    ax.plot(lam, mu, color=color, linewidth=2, label=label)

    # Add derivative annotation for a few key values
    if rho in [0.5, 0.8, 0.95]:
        deriv = mu_rho_derivative_at_zero(rho)
        ax.annotate(f"μ'(0+)={deriv:.2f}",
                   xy=(0.05, mu_rho(0.05, rho)),
                   xytext=(10, -15),
                   textcoords='offset points',
                   fontsize=8,
                   color=color,
                   alpha=0.7)

# Plot the wedge line μ = 1 - λ
ax.plot(lam, 1 - lam, 'k--', linewidth=2, label='μ = 1-λ (wedge)', alpha=0.5)

# Shade the admissible region for ρ=0.8 as an example
rho_example = 0.8
mu_example = mu_rho(lam, rho_example)
ax.fill_between(lam, 0, mu_example, alpha=0.1, color='blue',
                label=f'Admissible region (ρ*={rho_example})')

# Configure plot
ax.set_xlabel('λ', fontsize=14)
ax.set_ylabel('μ', fontsize=14)
ax.set_title('Maximal-Correlation Envelope: μ_ρ(λ) = (1-λ)/(1-λ+λρ²)', fontsize=16)
ax.set_xlim([0, 1])
ax.set_ylim([0, 1])
ax.grid(True, alpha=0.3)
ax.legend(loc='upper right', fontsize=10)
ax.set_aspect('equal')

# Add annotation about properties
props_text = (
    "Properties:\n"
    "• Decreasing in λ\n"
    "• Concave\n"
    "• μ(0) = 1\n"
    "• μ(1) = 1/(1+ρ²)\n"
    "• μ'(0+) = -ρ²"
)
ax.text(0.02, 0.35, props_text, transform=ax.transAxes,
        fontsize=10, verticalalignment='top',
        bbox=dict(boxstyle='round', facecolor='wheat', alpha=0.5))

plt.tight_layout()

# Save figure
output_path = str(PLOTS_DIR / 'envelope.pdf')
plt.savefig(output_path, dpi=300, bbox_inches='tight')
print(f"Saved envelope plot to {output_path}")

# Also save as PNG for easy viewing
png_path = str(PLOTS_DIR / 'envelope.png')
plt.savefig(png_path, dpi=150, bbox_inches='tight')
print(f"Saved envelope plot to {png_path}")

plt.show()
