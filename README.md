# Fixed-gap sample complexity of testing separable, stabilizer, and Gaussian convex hulls

**Author:** Shiwei Chen (Nanjing Tech University, Nanjing 211816, China; ORCID [0009-0001-2523-700X](https://orcid.org/0009-0001-2523-700X))

[Manuscript PDF](main.pdf) | [Lean 4 certificate](lean/LEAN_SCOPE.md) | [Citation](CITATION.cff) | [Zenodo DOI 10.5281/zenodo.25482714](https://doi.org/10.5281/zenodo.25482714)

## Overview

This repository contains the complete LaTeX manuscript, compiled PDF, exact rational verification suite, and scoped Lean 4.34.1 formalization certificate determining the fixed-gap endpoint sample complexity and near-tomographic interior sample complexity of testing membership in the closed convex hulls of separable (and bounded-Schmidt-number), stabilizer, fermionic Gaussian, and bosonic Gaussian quantum states under arbitrary joint measurements.

### Main results

Given i.i.d. copies of an unknown normal state $\rho$, write $D_K(\rho) = \inf_{\sigma\in K}\|\rho-\sigma\|_1/2$ and $F_K(\rho) = \sup_{\sigma\in K}\|\sqrt{\rho}\sqrt{\sigma}\|_1^2$ for the trace distance and squared fidelity to a trace-norm closed convex hull $K$. For any fixed feasible gap ($D_K\le a$ vs $D_K\ge b$, $0\le a<b<1$; or $F_K\ge f$ vs $F_K\le g$, $0<g<f\le 1$) and worst-case error at most $1/3$ under arbitrary joint POVMs:

1. **Sharp endpoint sample complexity (Theorem 1):** At exact membership on the yes side ($a=0$ or $f=1$):
   - **Separable states (`SEP`) and fixed Schmidt number $\chi\ge 1$** on $\mathbb{C}^d\otimes\mathbb{C}^d$: **$\Theta(d^3)$** copies, determining the dimension exponent for fixed trace-distance separation in the FOCS 2024 Workshop question and Open Quantum Problem E30 (shrinking-gap dependence remains open). For $v\to\infty$ and $u_0(\chi,\mathrm{gap})\le u\le v$, the bounds are $\Omega(uv^2/\log^4 v)$ and $O(uv^2)$, matching at $\Theta(uv^2)$ when $u\ge v^\gamma$ for fixed $\gamma>0$ (with constants allowed to depend on $\gamma$).
   - **Stabilizer hull (`STAB`)** on $n$ qubits: **$\Theta(2^n n^2)$** copies.
   - **Fermionic Gaussian hull (`FG`)** on $n$ modes (ordinary even, ordinary odd, union of both ordinary orbits, or displaced orbit): **$\Theta(2^n n^2\log n)$** copies.
   - **Bosonic Gaussian hull** (with displacement and squeezing, no energy cutoff): **no finite uniform copy bound**, already for a single mode.
2. **Interior thresholds approach tomography (Theorem 2):** Whenever $I/N\in K_N$ and the generating rays admit a trace-norm net of size $\exp(o(N))$ at every fixed radius, every fixed interior promise ($0<a<b<1$ or $0<g<f<1$) requires $\Omega(N^2/\log^4 N)$ copies, while full tomography gives $O(N^2)$ copies for inputs on the given $N$-dimensional space (and for the subspace extension when inputs are supported on the known $V_N$; the lower bound holds for unrestricted ambient inputs).
3. **Full-range fidelity compiler (Theorem 3 & Corollary 4):** Conditional on a dimension-free $\operatorname{poly}(1/\Delta)$ pure-ray overlap tester across all thresholds $0<g<f\le 1$ (discharged directly for bipartite Schmidt rank via spectrum estimation), full-range hull fidelity can be tested in $\operatorname{poly}(r,1/\Delta)$ copies for inputs of rank at most $r$, and in $\operatorname{poly}(k,1/\Delta)$ copies for arbitrary-rank inputs against mixtures of at most $k$ rays, in arbitrary separable Hilbert spaces.
4. **Trace-distance tests (Theorem 5):** For $0\le a<b<1$, the copy bounds are polynomial in $r,\chi,1/\Delta$ for Schmidt hulls (in arbitrary separable bipartite spaces) and in $n,r,1/\Delta$ for stabilizer and fermionic Gaussian hulls. With arbitrary input rank and at most $k$ comparator rays, replace $r$ by $k$ in these polynomial bounds.

## Contents

- `main.tex` -- Self-contained LaTeX manuscript (pure ASCII, LF endings).
- `main.pdf` -- Compiled PDF manuscript.
- `verify_certificates.py` -- Pure-stdlib exact rational verifier (zero floating-point arithmetic).
- `lean/` -- Scoped Lean 4.34.1 + Mathlib `v4.34.1` certificate (`QuantumConvexHullTesting`, 9 submodules, 79 kernel-checked public theorems, `CheckAxioms.lean`, `LEAN_SCOPE.md`).
- `CITATION.cff` -- Citation metadata.
- `LICENSE` -- MIT license.
- `SHA256SUMS.txt` -- File integrity checksums.

## Verification

### Exact Python verifier

Run the exact verifier from this directory (Python 3.10+, standard library only):

```bash
python -B verify_certificates.py           # exits 0 after passing all exact checks
python -O verify_certificates.py           # exits 1 (refuses disabled assertions)
python -B verify_certificates.py --mutate  # exits 1 (triggers a real mathematical assertion failure)
python -B verify_certificates.py --bad     # exits 2 (rejects unknown arguments)
```

### Scoped Lean 4.34.1 certificate

From an ASCII checkout of `lean/` (see `lean/LEAN_SCOPE.md` for the exact theorem-by-theorem mapping and scope):

```powershell
$env:LEAN_NUM_THREADS = '4'
lake exe cache get
lake build
lake env lean CheckAxioms.lean
lake env leanchecker --fresh QuantumConvexHullTesting
```

All 79 public theorems pass `lake build`, `CheckAxioms.lean` (depending only on `{propext, Classical.choice, Quot.sound}`), and `leanchecker --fresh` with zero `sorry` or custom axioms.

### Rebuilding the PDF

```bash
tectonic main.tex
```
