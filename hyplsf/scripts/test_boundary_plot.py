#!/usr/bin/env python3
"""Test plotting the HC boundary."""

import numpy as np
import matplotlib.pyplot as plt
from pathlib import Path

PLOTS_DIR = Path(__file__).resolve().parent / "data" / "plots"

data = np.load(PLOTS_DIR / 'contour_boyd2_fullview_data.npz')
r_hc = data['r_hc_boundary']
s_hc = data['s_hc_boundary']

fig, ax = plt.subplots(figsize=(10, 8))

# Plot boundary
ax.plot(r_hc, s_hc, 'o-', color='red', markersize=5, linewidth=2, label='HC boundary (boyd2)')

# Add reference lines
ax.plot([1, 50], [50, 1], 'k--', alpha=0.5, label='r·s = constant')
ax.plot([1, 50], [1, 50], 'b--', alpha=0.5, label='r = s')

ax.set_xlabel('r', fontsize=12)
ax.set_ylabel('s', fontsize=12)
ax.set_title('Hypercontractivity Boundary', fontsize=14)
ax.legend()
ax.grid(True, alpha=0.3)
ax.set_xlim(0.5, 10)
ax.set_ylim(0.5, 10)

plt.tight_layout()
plt.savefig(PLOTS_DIR / 'test_boundary.png', dpi=150)
print(f"Saved to {PLOTS_DIR / 'test_boundary.png'}")
