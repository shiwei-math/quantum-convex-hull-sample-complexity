import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Floor.Semiring

/-! A dimension-free risk bound and finite-outcome validation. -/
namespace QuantumConvexHullTesting.Iteration
open Finset
noncomputable section

private theorem div_le_iff_pos {a b t : Real} (hb : 0 < b) :
    Iff (a/b <= t) (a <= t*b) := by
  constructor
  . intro h
    field_simp at h
    simpa [mul_comm] using h
  . intro h
    field_simp
    simpa [mul_comm] using h

private theorem two_pow (n : Nat) : (1:Real) <= 2^n := by
  induction n with
  | zero => simp
  | succ n h => rw [pow_succ]; linarith

def depth (N : Real) : Nat :=
  Nat.ceil (Real.log (Real.log (2*N) / Real.log 2) / Real.log 2)

def batch (N H : Real) (J j : Nat) : Nat :=
  Nat.ceil (N*H / 2^(J-j))

theorem depth_discount {N : Real} (hN : 1 <= N) :
    Real.log N / 2^depth N <= Real.log 2 := by
  have hn : 0 < N := by linarith
  have hl := Real.log_pos (show (1:Real) < 2 by norm_num)
  have hp := Real.log_pos (show 1 < 2*N by linarith)
  have h : Real.log (Real.log (2*N) / Real.log 2) / Real.log 2 <=
      (depth N : Real) := Nat.le_ceil _
  have h' := (div_le_iff_pos hl).mp h
  rw [<- Real.log_pow, Real.log_le_log_iff (div_pos hp hl) (by positivity),
    div_le_iff_pos hl] at h'
  rw [div_le_iff_pos (by positivity), mul_comm]
  exact (Real.log_le_log hn (by linarith : N <= 2*N)).trans h'

theorem log_step {r s C A T : Real} {J j : Nat}
    (hr : 1 <= r) (hs : 0 < s) (hc : 1 <= C) (ha : 0 < A)
    (hj : j < J) (ht : A / 2^(J-j) <= T)
    (step : s <= C * (1 + Real.sqrt (A*r/T))) :
    Real.log s <= Real.log (2*C) + (Real.log r + ((J:Real)-j)*Real.log 2)/2 := by
  have pr : 0 < r := by linarith
  have pc : 0 < C := by linarith
  have pt : 0 < T := lt_of_lt_of_le (by positivity) ht
  have hu : A*r/T <= r * 2^(J-j) := by
    rw [div_le_iff_pos pt]
    have h := (div_le_iff_pos (by positivity)).mp ht
    nlinarith [mul_le_mul_of_nonneg_left h pr.le]
  have hl : 1 <= Real.sqrt (r * 2^(J-j)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity), one_pow]
    exact one_le_mul_of_one_le_of_one_le hr (two_pow _)
  have hb : s <= 2*C*Real.sqrt (r * 2^(J-j)) := by
    apply step.trans
    have := Real.sqrt_le_sqrt hu
    nlinarith [mul_le_mul_of_nonneg_left (show 1 + Real.sqrt (A*r/T) <=
      2*Real.sqrt (r * 2^(J-j)) by linarith) pc.le]
  have h := Real.log_le_log hs hb
  rw [Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity),
    Real.log_mul pr.ne' (by positivity), Real.log_pow, Nat.cast_sub hj.le] at h
  exact h

theorem unroll {R : Nat -> Real} {N C : Real} {J : Nat}
    (hc : 1 <= C) (base : Real.log (R 0) <= Real.log N)
    (step : forall j, j < J -> Real.log (R (j+1)) <=
      Real.log (2*C) + (Real.log (R j) + ((J:Real)-j)*Real.log 2)/2)
    (j : Nat) (hj : j <= J) :
    Real.log (R j) <= Real.log N / 2^j + 2*Real.log (2*C) +
      ((J:Real)-j+2)*Real.log 2 := by
  induction j with
  | zero =>
    simp only [Nat.cast_zero, pow_zero, div_one]
    have h := Real.log_nonneg (show 1 <= 2*C by linarith)
    have h' := Real.log_nonneg (show (1:Real) <= 2 by norm_num)
    linarith [mul_nonneg (show (0:Real) <= J by positivity) h']
  | succ j ih =>
    have h := ih (by omega)
    have k := step j (by omega)
    rw [Nat.cast_succ, pow_succ, <- div_div]
    linarith

/-- Equation (6), with the scheduled ceiling and no asymptotic notation. -/
theorem risk_bound {R : Nat -> Real} {N H C : Real}
    (hn : 1 <= N) (hh : 1 <= H) (hc : 1 <= C)
    (init : R 0 <= N) (floorR : forall j, j <= depth N -> 1 <= R j)
    (steps : forall j, j < depth N -> R (j+1) <=
      C * (1 + Real.sqrt (N*H*R j / batch N H (depth N) j))) :
    R (depth N) <= 32*C^2 := by
  have hp : forall j, j <= depth N -> 0 < R j :=
    fun j hj => lt_of_lt_of_le zero_lt_one (floorR j hj)
  have ha : 0 < N*H := mul_pos (by linarith) (by linarith)
  have h := unroll (R := R) (J := depth N) hc (Real.log_le_log (hp 0 (by omega)) init)
    (fun j hj => log_step (floorR j hj.le) (hp _ hj) hc ha hj (Nat.le_ceil _) (steps j hj))
    (depth N) le_rfl
  have he : Real.log (R (depth N)) <= 2*Real.log (2*C) + 3*Real.log 2 := by
    linarith [depth_discount hn]
  apply (Real.log_le_log_iff (hp _ le_rfl) (by positivity)).mp
  rw [show 32*C^2 = (2*C)^2 * 2^3 by ring, Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  norm_num
  exact he

variable {I : Type} [Fintype I]

def errorMass (p : I -> Real) (bad : I -> Prop) [DecidablePred bad] : Real :=
  (univ.filter bad).sum p

def secondMoment (p x : I -> Real) (q : Real) : Real :=
  univ.sum fun i => p i * (x i - q)^2

theorem finite_chebyshev {p x : I -> Real} {q d : Real}
    (hp : forall i, 0 <= p i) (bad : I -> Prop) [DecidablePred bad]
    (hd : 0 < d) (margin : forall i, bad i -> d^2 <= (x i - q)^2)
    (budget : 20 * secondMoment p x q <= d^2) :
    errorMass p bad <= 1/20 := by
  have a : errorMass p bad * d^2 <= secondMoment p x q := by
    unfold errorMass secondMoment
    rw [sum_mul]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset bad univ)
      (fun i _ _ => mul_nonneg (hp i) (sq_nonneg _)))
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (margin i (mem_filter.mp hi).2) (hp i)
  apply le_of_mul_le_mul_right _ (pow_pos hd 2)
  linarith

private theorem variance_budget {C v d q : Real} (hc : 1 <= C) (hv : 0 <= v)
    (h : 40*C*v <= d) (hq : q <= d) : 20*(C*(v^2 + v*q)) <= d^2 := by
  have hl : v <= d := by nlinarith
  have hd := hv.trans hl
  have a : v^2 + v*q <= 2*v*d := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left a (by linarith : 0 <= C),
    mul_le_mul_of_nonneg_right h hd]

/-- Use v = N/s. A threshold tie is accepted. -/
theorem weighted_swap {p x : I -> Real} {q eps C v : Real}
    (hp : forall i, 0 <= p i) (he : 0 < eps) (hc : 1 <= C)
    (hv : 0 <= v) (cost : 40*C*v <= eps^2)
    (var : secondMoment p x q <= C*(v^2 + v*q)) :
    And (q <= eps^2 -> errorMass p (fun i => 2*eps^2 < x i) <= 1/20)
        (4*eps^2 <= q -> errorMass p (fun i => x i <= 2*eps^2) <= 1/20) := by
  constructor
  . intro hq
    apply finite_chebyshev (x := x) (q := q) hp _ (pow_pos he 2)
    . intro i hi
      have h : eps^2 <= x i - q := by linarith
      nlinarith [sq_nonneg (x i - q - eps^2), mul_le_mul_of_nonneg_left h (sq_nonneg eps)]
    . linarith [variance_budget hc hv cost hq]
  . intro hq
    have qp : 0 < q := by nlinarith
    apply finite_chebyshev (x := x) (q := q) hp _ (show 0 < q/2 by positivity)
    . intro i hi
      rw [<- neg_sq (x i - q)]
      have h : q/2 <= -(x i - q) := by linarith
      nlinarith [sq_nonneg (-(x i - q) - q/2), mul_le_mul_of_nonneg_left h qp.le]
    . have a : v <= q/4 := by nlinarith
      have b : v^2 + v*q <= 2*v*q := by nlinarith
      have k := mul_le_mul_of_nonneg_right cost qp.le
      nlinarith [mul_le_mul_of_nonneg_left b (by linarith : 0 <= C),
        mul_le_mul_of_nonneg_right hq qp.le]

end
end QuantumConvexHullTesting.Iteration
