# Exact Resolution of Barnard–Steinerberger's $L^1$–$L^2$ Autocorrelation Inequality

Complete analytic resolution, uniqueness proof, discrete additive-combinatorial corollary, AST-pure zero-float exact-$\mathbb{Q}$ 50-digit verifier, and constructive `Init`-only Lean 4.36.0 formalization for the third autocorrelation inequality of Barnard & Steinerberger (*J. Number Theory* **210**, 2020) and Madrid & Ramos (*Comm. Pure Appl. Anal.* **20**, 2021):

$$\int_{-1/2}^{1/2} \int_{\mathbb{R}} f(x)\,f(x+t)\,dx\,dt \;\le\; C_3^* \,\|f\|_{L^1(\mathbb{R})}\,\|f\|_{L^2(\mathbb{R})}.$$

## Exact Sharp Constant
$$C_3^* \;=\; \frac{\sqrt{2\bigl(1 + 2(t^*)^2\bigr)}}{2\bigl(1 - \frac{t^*}{\sqrt{2}} + t^*\arctan t^*\bigr)} \;=\; 0.80558985192073900288930943332093377788851821226839\ldots$$
where $t^* = 0.17853938778467627772\ldots$ is the unique root in $(0, 1/\sqrt{2})$ of the strictly increasing transcendental equation
$$G(t) = \bigl(\pi - 4\arctan(\sqrt{2}\,t) + 2\sqrt{2}\arctan t\bigr)(1+2t^2) - 4\bigl(1-\sqrt{2}\,t + t\arctan t\bigr)\!\left(1-\tfrac{t}{\sqrt{2}} + t\arctan t\right) = 0.$$
This closes the entire standing gap $[0.80558, 0.87]$ and proves uniqueness of the explicit piecewise-trigonometric extremizer $f^*$ on $[-a^*, a^*]$ ($a^* \approx 0.54710753$) up to translation and nonzero scaling.

## Three-Layer Verification Stack
1. **Layer 1 (`scripts/verify_zero_float.py`):** AST-pure (`0` floats, `0 ast.Div`, `0 ast.Pow`, `0` numeric libraries) exact-$\mathbb{Q}$ verifier passing 10/10 certificates (`C01`–`C10`), including 50-digit rational enclosures and global monotonicity $G'(t) \ge 3.2288 > 3$ across 128 contiguous rational slices (`certificates/verified_manifest.json`).
2. **Layer 2 (`lean/BarnardSteinerbergerSharp.lean`, `lean/AuditAxioms.lean`):** 55 constructive `Init`-only Lean 4.36.0 theorems (`-DwarningAsError=true`, `0 sorry`, `0 Classical.choice`, `0 Lean.ofReduceBool`).
3. **Layer 3 (`tests/test_adversarial.py`):** 8 independent adversarial `pytest` checks (65-digit `mpmath` cross-check, direct adaptive quadrature of Euler–Lagrange residual $< 10^{-12}$, 24 adversarial test functions, L-BFGS-B convergence, discrete corollary convergence, and window scaling).

## Reproducing All Checks
```bash
python3 scripts/verify_zero_float.py
cd lean && lake build && lean -DwarningAsError=true BarnardSteinerbergerSharp.lean && LEAN_PATH=.lake/build/lib/lean lean -DwarningAsError=true AuditAxioms.lean && cd ..
pytest -v tests/test_adversarial.py
python3 scripts/make_figures.py
cd paper && pdflatex -interaction=nonstopmode main.tex && pdflatex -interaction=nonstopmode main.tex
```

## License
MIT License — Copyright (c) 2026 Lluis Eriksson.
