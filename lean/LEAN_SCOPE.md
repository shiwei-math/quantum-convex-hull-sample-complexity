# Scope of the Lean certificate

The reference manuscript is *Fixed-gap sample complexity of testing separable,
stabilizer, and Gaussian convex hulls*, December 21, 2026.
The current release `main.tex` has SHA-256 `cd5108097f9aee57c923a4f7188fb48623637921047572d0c92d9d0fabdd75cf`.
All theorem, corollary, lemma, remark, and equation numbers (Theorems 1, 2, 3, 5;
Corollary 4; Lemmas 6-13, 15; Remark 14; Equations (1)-(18)) match the typeset
manuscript 1-to-1; source line references in the tables below refer to the
pre-revision draft (`6e47d6f946b3631bd602874fc39240eb31c4800fe553d87e05893de575b1d19c`)
against which the formalization was initially constructed.
Numbers follow the typeset manuscript. For an unnumbered calculation the
tables identify its enclosing result and the relevant source lines.

Lean proves 79 public theorems in nine source files
organized below by five parts of the argument. Each theorem is in
`QuantumConvexHullTesting` followed by the file stem, for example
`QuantumConvexHullTesting.Metric.complete_square`. The root module
`QuantumConvexHullTesting.lean` imports all nine. The scope includes exact
identities, inequalities, and conditional implications with explicit
hypotheses. The full sampling theorems (Theorems 1, 2, 3 and 5) and
Corollary 4 remain outside the certificate.

### Lower-bound contraction inequality

In the proof of Theorem 1 after (13), the contraction witness uses the exact
eigenvalue inequality `s^2/(s+a) >= s-a` (with slack `a^2/(s+a)`), which replaces
the stronger pointwise inequality `s/(s+a) >= 1-a` that fails at `s=a=1/4`
(`1/2 < 3/4`). The theorems `Orbits.small_eigenvalue`, `Orbits.witness_contraction`,
and `Orbits.witness_sum` certify both the counterexample to the stronger inequality
and the direct bound `s^2/(s+a) >= s-a` used in the manuscript.
The rank bound used to count nonzero eigenvalues is a separate input.

## 1. Quadratic metric, measurement estimates and iteration

### Metric.lean

| Location in the manuscript | Lean theorems and scope |
|---|---|
| Section 2, (1), lines 409-420 | `complete_square`, `dual_max`, `variational_formula` compute the diagonal positive quadratic form, its attained maximum, and its supremum over finite real coordinates. |
| Section 2, (1), lines 416-420 | `hermitian_variational` restricts the supremum to Hermitian arrays. The two real coordinates per complex entry carry weight `(p_i+p_j)/2`. The optimizer divides the entry by that weight and respects conjugate symmetry. |
| Section 2, (2), lines 421-431 | `metric_scaling` proves coordinatewise comparison for positive weights. `eigenbasis_scaling` lifts the comparison from eigenvalues of two metrics in a common basis. `diagonal_trace_bound` assumes trace-one positive weights and proves the squared l1 bound for diagonal entries. |
| Lemma 6, proof of (3), lines 476-490 | `pgm_tangent` optimizes the given scalar logarithmic tangent inequality at `u=1/m` for positive `m`. |
| Lemma 6, proof of (3), lines 510-521 | `count_convolution` proves the binomial convolution by induction. `hypergeometric_uniform` gives output mass `1/(T+1)` for every `0 <= j <= T`, including `T=0`. `count_entropy_cost` bounds the log ratio by `log 2`. |
| Lemma 6, (3), used in Section 2.2, (4)-(5), lines 546-554 | `hellinger_term`, `binary_hellinger` and `binary_hellinger_extended` bound the squared difference of square roots by Bernoulli relative entropy in nats. Zero-probability summands vanish. The extended version assigns infinity when the second law gives zero mass to an outcome of positive first-law mass. `posterior_gap` applies finite weighted Cauchy-Schwarz given a finite KL budget and support inclusion. |

The diagonalization of general matrices, the resolvent calculus for the
integral pretty-good measurement, quantum data processing, and the full
posterior and learning inequalities (3) and (5) remain analytic inputs.
Equation (2) for arbitrary noncommuting metrics is outside these coordinate
results.

### Iteration.lean

| Location in the manuscript | Lean theorems and scope |
|---|---|
| Theorem 1 upper bound, Section 2.3, (6), lines 684-716 | `depth_discount` handles `J=ceil(log_2(log_2(2N)))` including `N=1`. `log_step` converts the one-step risk bound to the stated logarithmic inequality. `unroll` bounds the recursion at every stage. `risk_bound` gives `R_J <= 32 C_4^2` from (6), `R_j >= 1`, `N,H,C_4 >= 1`, and the actual ceiling schedule `T_j=ceil(NH/2^(J-j))`. |
| Lemma 9, (7), and Theorem 1 upper bound, lines 725-740 and 768-775 | `finite_chebyshev` bounds the mass of a finite bad event by a second moment. `weighted_swap` takes the variance bound in (7) with `v=N/s`, `C_6 >= 1` and `40 C_6 v <= eps^2`. It bounds rejection for `q <= eps^2` and acceptance for `q >= 4 eps^2` by `1/20` each. Ties at `2 eps^2` are accepted. |

Private arithmetic helpers `div_le_iff_pos` and `two_pow` support (6).
`variance_budget` supports the use of (7). The physical swap observable,
its mean and variance calculation, conditional training risk, copy count,
and minimax argument remain outside the formalization.

## 2. Coarse sampling

### Channels.lean

| Location in the manuscript | Lean theorems and scope |
|---|---|
| Lemma 7 for (4), lines 600-622 | `schmidt_inverse` uses the private identity `cancel_idempotent` to prove the left inverse of `(1+A)(1+B)/4` for commuting idempotents in a possibly noncommutative real algebra. |
| Lemma 8 for (4), lines 655-669 | `spin_signed_inverse` proves the difference and sum bounds for `bPlus=a/(2a-1)` and `bMinus=(1-a)/(2a-1)` given `a >= 81/100`. `spin_nonnegative` also requires `a <= 1`. |
| Lemma 8 hypothesis maintained before (6), lines 697-701 | `geometric_step` shifts the weighted iterates of the average channel. `geometric_summable` proves convergence for a bounded orbit in a complete normed real space. `channel_domination` uses positivity, order closedness and a supplied sum. `geometric_update` combines them to give `P/2 <= Q` and both `B_+(Q), B_-(Q) <= 4 Q` for the actual infinite sum. |

### Beta.lean

Here `h=d+2` for a natural number `d`. The density on the cap is
`(d+1)(1-x)^d` and the integrals are real interval integrals on
`[1/2,1]` with respect to volume.

| Location in the manuscript | Lean theorems and scope |
|---|---|
| Lemma 7, lines 586-592 | `cap_power`, `cap_probability` and `cap_mean` integrate the power, compute cap mass `2^(1-h)`, and obtain conditional mean `(h+1)/(2h)`. |
| Lemma 7, lines 593-598 | `root_chord` proves the pointwise square-root inequality. `root_expectation` integrates it and proves the upper bound one. `sinc_loss` uses the cubic sine estimate. `phase_bound` gives `theta >= sqrt(3/(2h))` for any positive solution of the phase equation. |

The Haar distribution of the coordinate, existence of the chosen phase,
information costs, spin decomposition and twirl, and realization of the
positive maps as quantum channels require additional arguments.

## 3. Cone corrections and common-reserve thinning

### Moments.lean

| Location in the manuscript | Lean theorems and scope |
|---|---|
| Lemma 10, (8), lines 824-836 | `markov_quotient` solves the scalar implication from the quotient estimate and `R >= 4 h^2` to `M <= 6`. |
| Lemma 10, (8), lines 837-847 | `lagrange_weight` bounds `((1+s)j/s)^j/j!` by `(exp(1)(1+s)/s)^j` for all `j >= 0`, `s > 0`, via the exponential series. |
| Lemma 10, (8), lines 849-860 | `correction_mass` uses a finite signed representation on the constant test, `L(1)=0`, nonnegative weights and trace, and the weighted budget. It obtains equal masses and `m <= eta/2`. `corrected_moment` transfers a scalar moment identity through the common normalization. |
| Lemma 11, (9)-(10), lines 951-972 | `thinning` proves the binomial factorial-moment identity on `j <= s <= t`. `reserve_thinning` includes the factor `(N (lam/eta)^2)^j` and yields `choose(t,j) (N lam^2/eta)^j` for positive `eta`, also when `j>t`. `reserve_majorant` gives `w^j/j!` for nonnegative `N`. |
| Theorem 1 lower bound, Section 4.2, using (10)-(12), lines 1070-1084 | `summable_tail` proves summability starting at index `h+1`. `factorial_tail` and `dyadic_tail` bound the infinite sum for `x >= 0` by `x^(h+1) exp(x)/(h+1)!` and `2^(-h) exp(2x)`, respectively. |

The polynomial derivative inequality, interpolation denominator estimate,
dual representation, construction of the cone laws and moment tensors,
random embeddings, concentration and hybrid trace bound require the rest
of Lemmas 10 and 11.

## 4. Orbit products, witnesses and the bosonic head

### Orbits.lean

| Location in the manuscript | Lean theorems and scope |
|---|---|
| Lemma 12(1), proof of (11), lines 1037-1051, and Section 8, lines 1642-1643 | `beta_row` splits a rising product at two positions. `beta_tail` proves equality of the products over `1 <= j < n` and the tail rows. The additional row `j=0` in `tailProduct` is empty. `weyl_tail` reverses indices to identify the product over `1 <= i < j <= n` of `(2n-i-j)/(p+2n-i-j)`. `orbit_bound` bounds it by `(2n/p)^(n(n-1)/2)` for `p>0`. The identities include `p=0`. |
| Theorem 1, proof after (13), lines 1101-1111 | `witness_contraction` and `witness_sum` give the repaired inequality for nonnegative eigenvalues and positive shift, losing at most the shift per listed eigenvalue. `small_eigenvalue` certifies the counterexample above. |
| Theorem 1, consequence of (13), lines 1087-1099 | `witness_fidelity` bounds squared binary fidelity by `4 z` for probabilities `p >= 1-z` and `q <= z`. Each square-root term is at most `sqrt z`. |

Private helpers `rise_add`, `rise_pos`, `reverse_interval` and
`product_bound` implement the product argument in Lemma 12. The proof
compares explicit products. Identifying the Haar random variable, proving
the representation-theoretic dimension formula, tilted moments (11)-(12),
constructing a separating effect and invoking quantum data processing
remain separate.

### Boson.lean and Bargmann.lean

| Location in the manuscript | Lean theorems and scope |
|---|---|
| Section 5.2, Lemma 13, lines 1219-1225 and 1243-1249 | In `Boson`, `creation n` acts on the complex Euclidean space of dimension `n+1`. `bottom_zero` and `creation_entry` specify its coordinates. `energy_entry`, `energy` and `energy_square` give exact squared norms on arbitrary vectors. |
| Lemma 13, lines 1244-1249 | `ket_norm`, `energy_ket` and `square_ket` compute the unit-vector values. `creation_norm`, `square_norm` and `head_norms` prove the actual squared continuous linear operator norms `N-1` and `(N-1)(N-2)` for `N >= 2`, including the zero square at `N=2`. Private helpers `upper` and `lower` relate energy bounds to operator norms. |
| Lemma 13, lines 1247-1249, and Section 8, lines 1648-1650 | `missing_projection` uses `N=n+1` and two extra output levels to evaluate the twice-raised top ket. It gives squared norm `N(N+1) > N^2`. |
| Section 5.2, lines 1219-1222 and 1243-1246, and Section 8, lines 1648-1649 | In `Bargmann`, `exponent_derivative` and `gaussian_derivative` differentiate the complex formal series `c exp(a X^2/2 + b X)`. `first_coefficient` and `coefficient_recurrence` prove `c_1 = b c_0` and `j c_j = b c_(j-1) + a c_(j-2)` for `j >= 2`. These are ordinary power-series coefficients, before multiplication by `sqrt(j!)` for Fock coordinates. |

The infinite-dimensional creation operator, analytic tail estimates,
nets, the channel (15), and the bosonic conclusions of Theorems 1 and 2
are outside this scope.

## 5. Fidelity and trace-distance compilers

### Compilers.lean

| Location in the manuscript | Lean theorems and scope |
|---|---|
| Theorem 3, Section 6.2, lines 1406-1418, reused in Theorem 5, lines 1570-1574 | `or_lower` and `or_upper` bound `x/(x+1/10)` below by `10x/11` on the unit interval and above by `10x` on the nonnegative axis. |
| Theorem 3(2), lines 1420-1431 | `fidelity_cutoff` gives `2 sqrt(2ks) < Delta/16` at `s=(Delta/64)^2/k` for positive gap and cap. |
| Theorem 3(2), (17), lines 1444-1453 | `swap_moments` sums all ordered pairs for any positive number `l` of program copies. Given individual means `x`, equal-pair moments one and distinct-pair moments `x^2`, it derives mean `x` and variance `(1-x^2)/l`. |
| Theorem 5, Section 7.1, (18), lines 1474-1483, and Section 8, lines 1651-1652 | `ray_determinants` factors both two-dimensional characteristic determinants for a real unit vector `(a,b)` against the first ray. `coherent_gap` computes the half absolute sums for eigenvalues `+/-b` and `+/-b^2`, proving `b > b^2` on the open unit interval. |
| Theorem 5, Section 7.1, following (18), lines 1494-1501 | `powers_stormer` proves the finite diagonal inequality for nonnegative arrays. |
| Theorem 5(2), Section 7.2, lines 1557-1566 | `positive_trace` expresses half the l1 norm of a zero-sum eigenvalue list as its positive sum. `rank_frobenius` uses at most `r` positive entries to give `D <= sqrt(r) * frobenius(e)` for the eigenvalues `e` of `rho-sigma`. Relating the positive rank to the input rank and comparing two optimizing effects require separate operator arguments. |
| Theorem 5, term cap, lines 1576-1599 | `trace_cutoff` gives `2 k s' = Delta/64` for `s' = Delta/(128 k)`, `k > 0`. |

The frame formula (16), purification removal in Lemma 15, operator
monotonicity, quantum swap contractions, coherent filtering, preservation
of spectra by (18), tomography and implementation of the full compilers
are outside the proved statements.

## Reproduction

Use the pinned Lean and Mathlib releases v4.34.1. In PowerShell run

```powershell
$env:LEAN_NUM_THREADS = '4'
lake exe cache get
lake build
lake env lean CheckAxioms.lean
lake env leanchecker --fresh QuantumConvexHullTesting
```

`CheckAxioms.lean` requests a dependency report for every public theorem.
The allowed set is `propext`, `Classical.choice` and `Quot.sound`.
Private helper uses are included transitively. The fresh replay uses
Lean's kernel to recheck the root module and its imported constants in
an empty environment. Dependency sources and generated build artifacts
under `.lake` are outside the project source set.
