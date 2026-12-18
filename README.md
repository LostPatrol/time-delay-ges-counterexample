# Pointwise quadratic dissipation in tame delay systems

The paper compares scalar exponential memory with a two-state construction that loses exponential and input-to-state stability while retaining a finite energy gain.

- [Paper PDF](manuscript/mcss.pdf) and [TeX source](manuscript/mcss.tex)
- [Supplement PDF](manuscript/ESM_1.pdf) and [TeX source](manuscript/ESM_1.tex)

## Reproduce the checks

Run from the repository root with Python 3.13 and assertions enabled. The checks use the standard library.

```sh
python reproduction/check_mcss_bounds.py
python reproduction/check_new_constants.py
python reproduction/check_q_variant.py
python reproduction/check_scalar_horizons.py
```

These scripts check bounds, construction constants, the finite-smoothness variant and the scalar time horizon. The last command reproduces the rows for ε = 1/64. The analytic trajectory arguments are in the supplement.

## Build the PDFs

Place `sn-jnl.cls` and `sn-basic.bst` from the Springer Nature template in `manuscript/`. Use TeX Live with pdfLaTeX.

In [manuscript](manuscript) run

```sh
pdflatex mcss.tex
bibtex mcss
pdflatex mcss.tex
pdflatex mcss.tex

pdflatex ESM_1.tex
bibtex ESM_1
pdflatex ESM_1.tex
pdflatex ESM_1.tex
```

[Original papers and statements](SOURCES.md)

## Lean checks

From [formal](formal), use Lean 4.36.0 and the pinned Mathlib revision.

```sh
lake exe cache get
lake build
```

The default build includes CertifiedBounds, QuantitativeBridges and DriverBridges. The geometric and trajectory arguments are in the supplement.
