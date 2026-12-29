#!/usr/bin/env python3
"""
Plot the maximal-correlation envelope:

    μ_ρ(λ) = (1 - λ) / (1 - λ + λρ²)

where ρ = ρ_★ is the maximal correlation.

This envelope provides an upper bound on the admissible band boundary μ*(λ).
"""

import numpy as np
import matplotlib.pyplot as plt
import argparse
from pathlib import Path

PLOTS_DIR = Path(__file__).resolve().parent / "data" / "plots"


def mu_rho(lam, rho, eps=1e-12):
    """
    Maximal-correlation envelope.

    μ_ρ(λ) = (1 - λ) / (1 - λ + λρ²)

    Note: The derivative at 0+ is -ρ².
    """
    # At λ=1, the limit is 0 for ρ>0, and undefined for ρ=0
    denominator = (1 - lam) + lam * rho**2
    # Avoid division by zero
    if isinstance(lam, np.ndarray):
        result = np.zeros_like(lam)
        mask = np.abs(denominator) > eps
        result[mask] = (1 - lam[mask]) / denominator[mask]
        return result
    else:
        if abs(denominator) < eps:
            return 0.0
        return (1 - lam) / denominator


def wedge(lam):
    """The wedge line: μ = 1 - λ"""
    return 1 - lam


def main():
    parser = argparse.ArgumentParser(
        description='Plot the maximal-correlation envelope'
    )
    parser.add_argument('--rho-values', type=float, nargs='+',
                        default=[0.0, 0.2, 0.4, 0.6, 0.8, 1.0],
                        help='Values of ρ to plot (default: 0.0 0.2 0.4 0.6 0.8 1.0)')
    parser.add_argument('--output', type=str, default=str(PLOTS_DIR / 'maxcorr_envelope.png'),
                        help='Output file path')
    parser.add_argument('--dpi', type=int, default=200,
                        help='DPI for output image')

    args = parser.parse_args()

    print("=" * 60)
    print("Maximal-Correlation Envelope")
    print("=" * 60)

    # Lambda values (from 0 to 1)
    lam = np.linspace(0, 1, 500)

    # Create figure
    fig, ax = plt.subplots(figsize=(10, 8))

    # Plot the wedge (lower bound)
    ax.plot(lam, wedge(lam), 'k--', linewidth=2.5, label=r'Wedge: $\mu = 1 - \lambda$', zorder=10)

    # Plot envelopes for different ρ values
    colors = plt.cm.viridis(np.linspace(0, 1, len(args.rho_values)))

    for rho, color in zip(args.rho_values, colors):
        mu = mu_rho(lam, rho)

        if rho == 0:
            label = f'$\\rho = {rho:.1f}$ (independent)'
        elif rho == 1:
            label = f'$\\rho = {rho:.1f}$ (perfect correlation)'
        else:
            label = f'$\\rho = {rho:.1f}$'

        ax.plot(lam, mu, linewidth=2, color=color, label=label)

    # Formatting
    ax.set_xlabel(r'$\lambda$', fontsize=14)
    ax.set_ylabel(r'$\mu$', fontsize=14)
    ax.set_title(r'Maximal-Correlation Envelope: $\mu_\rho(\lambda) = \frac{1-\lambda}{1-\lambda+\lambda\rho^2}$',
                 fontsize=14, pad=20)

    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1)
    ax.grid(True, alpha=0.3)
    ax.legend(loc='upper right', fontsize=11, framealpha=0.9)

    # Add text annotation about the derivative
    ax.text(0.05, 0.05, r"$\mu_\rho'(0^+) = -\rho^2$",
            fontsize=12, bbox=dict(boxstyle='round', facecolor='wheat', alpha=0.8),
            transform=ax.transAxes)

    plt.tight_layout()

    # Save figure
    print(f"\nSaving figure to {args.output}...")
    plt.savefig(args.output, dpi=args.dpi, bbox_inches='tight')
    print("Done!")

    # Print some values
    print(f"\n{'='*60}")
    print("Sample Values")
    print(f"{'='*60}")
    print(f"{'λ':<10} {'ρ=0.0':<12} {'ρ=0.5':<12} {'ρ=0.8':<12} {'ρ=1.0':<12}")
    print("-" * 60)

    for l in [0.0, 0.25, 0.5, 0.75, 1.0]:
        values = [f"{mu_rho(l, r):.6f}" for r in [0.0, 0.5, 0.8, 1.0]]
        print(f"{l:<10.2f} {values[0]:<12} {values[1]:<12} {values[2]:<12} {values[3]:<12}")

    # Show derivative at 0
    print(f"\n{'='*60}")
    print("Derivative at λ = 0+")
    print(f"{'='*60}")
    for rho in args.rho_values:
        deriv = -rho**2
        print(f"ρ = {rho:.2f}: μ'(0+) = {deriv:.4f}")


if __name__ == "__main__":
    main()
