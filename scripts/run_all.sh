#!/usr/bin/env bash
set -euo pipefail

echo "=== LAYER 1: ZERO-FLOAT EXACT-Q ==="
python3 scripts/verify_zero_float.py

echo "=== LAYER 2: LEAN 4.36.0 BUILD AND AUDIT ==="
cd lean
lake build
lean -DwarningAsError=true BarnardSteinerbergerSharp.lean
LEAN_PATH=.lake/build/lib/lean lean -DwarningAsError=true AuditAxioms.lean > ../certificates/lean_axioms_audit.txt
cd ..
if grep -E "Classical|sorry|ofReduceBool|native" certificates/lean_axioms_audit.txt; then
  echo "BAD AXIOM FOUND!"
  exit 1
fi
echo "ZERO_BAD_AXIOMS_CONFIRMED"
wc -l certificates/lean_axioms_audit.txt

echo "=== LAYER 3: PYTEST ADVERSARIAL ==="
pytest -v tests/test_adversarial.py

echo "=== FIGURES ==="
python3 scripts/make_figures.py

echo "=== PDFLATEX COMPILE ==="
cd paper
pdflatex -interaction=nonstopmode main.tex > /dev/null
pdflatex -interaction=nonstopmode main.tex > pdflatex_pass2.log
grep -E "Warning|Overfull|Underfull|Undefined" pdflatex_pass2.log || echo "ZERO_LATEX_WARNINGS_OVERFULLS"
pdfinfo main.pdf | grep -E "Pages:|Page size:"
sha256sum main.pdf
cd ..
echo "ALL_LAYERS_AND_PDF_COMPLETE"
