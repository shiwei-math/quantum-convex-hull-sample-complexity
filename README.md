# Exact sample complexity of testing quantum separability, stabilizer, and Gaussian convex hulls

**Author:** Shiwei Chen (Nanjing Tech University, Nanjing 211816, China; ORCID [0009-0001-2523-700X](https://orcid.org/0009-0001-2523-700X))

## Overview

This repository contains the complete LaTeX manuscript, compiled PDF, and exact rational verification suite determining the sharp endpoint sample complexity and near-tomographic interior sample complexity of testing membership in the closed convex hulls of separable (and bounded-Schmidt-number), stabilizer, fermionic Gaussian, and bosonic Gaussian quantum states under arbitrary joint measurements.

### Main results

Given i.i.d. copies of an unknown normal state $\rho$, write $D_K(\rho) = \inf_{\sigma\in K}\|\rho-\sigma\|_1/2$ and $F_K(\rho) = \sup_{\sigma\in K}\|\sqrt{\rho}\sqrt{\sigma}\|_1^2$ for the trace distance and squared fidelity to a trace-norm closed convex hull $K$. For any fixed feasible gap ($D_K\le a$ vs $D_K\ge b$, $0\le a<b<1$; or $F_K\ge f$ vs $F_K\le g$, $0<g<f\le 1$) and worst-case error at most $1/3$ under arbitrary joint POVMs:

1. **Sharp endpoint sample complexity (Theorem 1):** At exact membership on the yes side ($a=0$ or $f=1$):
   - **Separable states (`SEP`) and fixed Schmidt number $\chi\ge 1$** on $\mathbb{C}^d\otimes\mathbb{C}^d$: **$\Theta(d^3)$** copies (resolving the FOCS 2024 Open Question / OpenQuantumProblems.com E30 gap between $\Omega(d^2)$ and $O(d^4)$ at fixed gap). For unbalanced dimensions $u\le v$, $O(uv^2)$ vs $\Omega(uv^2/\log^4 v)$, with exact match $\Theta(uv^2)$ whenever $u\ge v^\gamma$ for fixed $\gamma>0$.
   - **Stabilizer hull (`STAB`)** on $n$ qubits: **$\Theta(2^n n^2)$** copies.
   - **Fermionic Gaussian hull (`FG`)** on $n$ modes (both or fixed parity, ordinary or displaced orbit): **$\Theta(2^n n^2\log n)$** copies.
   - **Bosonic Gaussian hull** (with displacement and squeezing, no energy cutoff): **no finite uniform copy bound**, already for a single mode.
2. **Interior thresholds approach tomography (Theorem 2):** Whenever $I/N\in K_N$ and the generating rays admit a trace-norm net of size $\exp(o(N))$ at every fixed radius, every fixed interior promise ($0<a<b<1$ or $0<g<f<1$) requires $\Omega(N^2/\log^4 N)$ copies, matching $O(N^2)$ tomography up to $\operatorname{polylog}(N)$.
3. **Full-range rank-bounded and term-capped fidelity compiler (Theorem 3):** Given a dimension-free $\operatorname{poly}(1/\Delta)$ pure-ray overlap tester, full-range hull fidelity is testable in $\operatorname{poly}(r,1/\Delta)$ copies for inputs of rank at most $r$, and in $\operatorname{poly}(k,1/\Delta)$ copies for arbitrary-rank inputs against mixtures of at most $k$ rays, in arbitrary separable (including infinite-dimensional) Hilbert spaces.
4. **Full-range positive trace-distance regimes (Theorem 4):** At all trace thresholds separated by $\Delta=b-a>0$, `SEP` and fixed Schmidt number $\chi\ge 1$ admit dimension-free $\operatorname{poly}(r,\chi,1/\Delta)$ tests (and $\operatorname{poly}(n,r,1/\Delta)$ for `STAB` and `FG`), with $r$ replaced by $\operatorname{poly}(k,1/\Delta)$ on arbitrary-rank inputs when the comparator has at most $k$ terms.

## Contents

- `main.tex` -- Self-contained LaTeX manuscript (pure ASCII, LF endings).
- `main.pdf` -- Compiled PDF manuscript.
- `verify_certificates.py` -- Pure-stdlib exact rational verifier (zero floating-point arithmetic).
- `CITATION.cff` -- Citation metadata.
- `LICENSE` -- MIT license.
- `SHA256SUMS.txt` -- File integrity checksums.

## Verification

Run the exact verifier from this directory (Python 3.10+, standard library only):

```bash
python -B verify_certificates.py           # exits 0 after passing all exact checks
python -O verify_certificates.py           # exits 1 (refuses disabled assertions)
python -B verify_certificates.py --mutate  # exits 1 (triggers a real mathematical assertion failure)
python -B verify_certificates.py --bad     # exits 2 (rejects unknown arguments)
```

To rebuild `main.pdf`:

```bash
tectonic main.tex
```
