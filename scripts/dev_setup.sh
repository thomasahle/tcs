#!/usr/bin/env bash
set -euo pipefail

PY=${PYTHON:-python3.12}
VENV_DIR=${VENV_DIR:-.venv}

echo "[dev-setup] Using Python: $PY"

if [ ! -d "$VENV_DIR" ]; then
  echo "[dev-setup] Creating venv at $VENV_DIR"
  $PY -m venv "$VENV_DIR"
fi

echo "[dev-setup] Activating venv"
source "$VENV_DIR/bin/activate"

echo "[dev-setup] Upgrading pip/setuptools/wheel"
python -m pip install -U pip setuptools wheel

echo "[dev-setup] Installing requirements.txt"
python -m pip install -r requirements.txt

cat <<'NOTE'

Notes:
- Torch: the requirements.txt specifies torch>=2.3 (CPU). If you need a
  platform-specific build (e.g., Apple Silicon GPU), follow PyTorch’s
  installation selector and reinstall torch accordingly.

- CVXPY solvers: SCS and ECOS are included. If you have MOSEK and a license,
  CVXPY can use it, but it is not required.

- To use python3.12 explicitly, run:
    PYTHON=python3.12 scripts/dev_setup.sh

Done.
NOTE

