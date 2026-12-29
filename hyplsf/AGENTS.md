# Repository Guidelines

## Project Structure & Module Organization
The paper is `dnns.tex`, with its sections under `newparts/` (e.g. `newparts/introduction.tex`) and its figures under `figures/pdp/`. The built paper is kept at `dnns.pdf` in this folder; aux files go to `build/`. The older notes (the 2020–2026 monograph `hyplsf.tex` with its chapters in `parts/`, and the 2021 scratch note `decode.tex`) are kept in `old/` for reference and are not part of the paper. Source figures belong in `figures/`, and keep generated data inside `scripts/data/` to avoid polluting versioned assets. Numerical experiments and plotting helpers live in `scripts/` (PyTorch prototypes, statistical routines, etc.). Conversational agent helpers are stored in `marco/` and should stay self-contained.

## Build, Test, and Development Commands
- `latexmk -pdf -shell-escape -outdir=build dnns.tex`, then `cp build/dnns.pdf dnns.pdf` – compile the paper and update the shared PDF; `-shell-escape` is required for minted.
- `cd old && latexmk -pdf -shell-escape -outdir=build hyplsf.tex` (or `decode.tex`) – compile the old notes, if ever needed.
- `python -m venv .venv && source .venv/bin/activate` – optional virtual environment for Python tooling.
- `python scripts/plot_data.py` (or similar module) – regenerate figures before exporting to `figures/`.

## Coding Style & Naming Conventions
Follow LaTeX indentation of two spaces for nested environments and keep packages declared in `newparts/header.tex`. Reference sections via `\input{newparts/...}` so the build script tracks dependencies. Python prototypes follow PEP 8: four-space indents, snake_case functions, and module-level constants in UPPER_CASE. Prefer explicit tensor shapes and inline comments when a derivation step is non-obvious. Use docstrings to note parameter ranges and expected tensor dimensions.

## Testing Guidelines
There is no automated test harness; instead, run `latexmk` after every substantial change and review the log for warnings. For Python, supply minimal reproducible scripts and validate numerics with quick assertions (`python scripts/newton.py`) before committing. If you add tests, place them under `scripts/tests/` and run `python -m pytest` so future contributors share a common command.

## Commit & Pull Request Guidelines
Commits in this project are short and imperative (e.g. `new code`, `Updated hyplsf`). Keep titles under 60 characters, focus each commit on one logical change, and document any generated artifacts or figures in the body. Pull requests should include: a brief problem statement, the solution outline, commands run (`latexmk`, scripts), and regenerated asset locations. Link related issues where applicable and attach key PDFs or screenshots when visual output changes.

## Environment & Configuration
The repository targets Python 3.8.2 (`.python-version`). Ensure the `latexmk` toolchain includes `pdflatex` with shell-escape support and the Minted package. Before pushing, clear transient LaTeX artefacts unless they are produced inside `build/`.
