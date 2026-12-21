import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination

/-! Scalar tests, spectral moments, and finite-rank inequalities. -/
namespace QuantumConvexHullTesting.Compilers
open Finset
noncomputable section

theorem or_lower {x : Real} (hx : 0 <= x) (hu : x <= 1) :
    (10/11)*x <= x/(x+1/10) := by
  field_simp
  nlinarith

theorem or_upper {x : Real} (hx : 0 <= x) : x/(x+1/10) <= 10*x := by
  field_simp
  nlinarith

def swapMean {l : Nat} (m : Fin l -> Real) : Real := univ.sum m / l

def swapVariance {l : Nat} (m : Fin l -> Real) (p : Fin l -> Fin l -> Real) : Real :=
  (univ.sum fun i => univ.sum (p i)) / (l:Real)^2 - swapMean m ^ 2

/-- Ordered pair contractions are the input from the swap calculation. -/
theorem swap_moments {l : Nat} (hl : 0 < l) {x : Real}
    {m : Fin l -> Real} {p : Fin l -> Fin l -> Real} (hm : forall i, m i = x)
    (hd : forall i, p i i = 1) (ho : forall i j, Ne i j -> p i j = x^2) :
    And (swapMean m = x) (swapVariance m p = (1-x^2)/l) := by
  have lp : (0:Real) < l := by exact_mod_cast hl
  have h1 : swapMean m = x := by
    rw [swapMean, show m = fun _ => x from funext hm, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have h2 (i : Fin l) : univ.sum (p i) = (l:Real)*x^2 + (1-x^2) := by
    have e : p i = (fun j => x^2 + if j = i then 1-x^2 else 0) := by
      funext j
      by_cases hj : j = i
      . subst j
        rw [hd, ite_eq_left rfl]
        ring
      . simp [ho i j (Ne.symm hj), hj]
    rw [e, sum_add_distrib]
    simp
  refine And.intro h1 ?_
  rw [swapVariance, h1]
  simp only [h2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem fidelity_cutoff {k delta : Real} (hk : 0 < k) (hd : 0 < delta) :
    2*Real.sqrt (2*k*((delta/64)^2/k)) < delta/16 := by
  have h : 2*k*((delta/64)^2/k) = 2*(delta/64)^2 := by field_simp
  rw [h]
  have v := Real.sq_sqrt (show 0 <= 2*(delta/64)^2 by positivity)
  nlinarith [Real.sqrt_nonneg (2*(delta/64)^2), sq_pos_of_pos hd]

theorem trace_cutoff {k : Real} (hk : 0 < k) (delta : Real) :
    2*k*(delta/(128*k)) = delta/64 := by field_simp; ring

variable {I : Type} [Fintype I]

theorem powers_stormer {a b : I -> Real} (ha : forall i, 0 <= a i)
    (hb : forall i, 0 <= b i) :
    univ.sum (fun i => (a i-b i)^2) <= univ.sum (fun i => abs (a i^2-b i^2)) := by
  refine sum_le_sum ?_
  intro i _
  rcases le_total (a i) (b i) with h | h
  . have h' := mul_le_mul_of_nonneg_left h (ha i)
    nlinarith [neg_le_abs (a i^2-b i^2)]
  . have h' := mul_le_mul_of_nonneg_left h (hb i)
    nlinarith [le_abs_self (a i^2-b i^2)]

def distance (e : I -> Real) : Real := (univ.sum fun i => abs (e i))/2
def frobenius (e : I -> Real) : Real := Real.sqrt (univ.sum fun i => e i^2)
def positives (e : I -> Real) := univ.filter (fun i => 0 < e i)

theorem positive_trace {e : I -> Real} (ht : univ.sum e = 0) :
    distance e = (positives e).sum e := by
  unfold distance positives
  rw [sum_filter, div_eq_iff (by norm_num : Ne (2:Real) 0)]
  have h : (univ.sum fun i => abs (e i)) + univ.sum e =
      (univ.sum fun i => if 0 < e i then e i else 0)*2 := by
    rw [<- sum_add_distrib, sum_mul]
    refine sum_congr rfl ?_
    intro i _
    by_cases hi : 0 < e i
    . rw [abs_of_pos hi, ite_eq_left hi]
      ring
    . rw [abs_of_nonpos (le_of_not_gt hi), ite_eq_right hi]
      ring
  rwa [ht, add_zero] at h

theorem rank_frobenius {e : I -> Real} (ht : univ.sum e = 0) {r : Nat}
    (hr : (positives e).card <= r) :
    distance e <= Real.sqrt r * frobenius e := by
  rw [positive_trace ht]
  have h := Real.sum_mul_le_sqrt_mul_sqrt (positives e) (fun _ => 1) e
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  have hs : (positives e).sum (fun i => e i^2) <= univ.sum (fun i => e i^2) :=
    sum_le_univ_sum_of_nonneg (fun i => sq_nonneg (e i))
  exact h.trans (mul_le_mul (Real.sqrt_le_sqrt (by exact_mod_cast hr))
    (Real.sqrt_le_sqrt hs) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Characteristic determinants of the two differences from |0><0|. -/
theorem ray_determinants {a b : Real} (h : a^2+b^2 = 1) (t : Real) :
    And (Matrix.det !![t-(a^2-1), -(a*b); -(a*b), t-b^2] = (t-b)*(t+b))
      (Matrix.det !![t-(a^2-1), (0:Real); 0, t-b^2] = (t-b^2)*(t+b^2)) := by
  have e : a^2-1 = -b^2 := by linarith
  rw [Matrix.det_fin_two_of, Matrix.det_fin_two_of, e]
  constructor
  . linear_combination -b^2 * h
  . ring

theorem coherent_gap {b : Real} (hb : 0 < b) (hu : b < 1) :
    And ((abs b + abs (-b))/2 = b)
      (And ((abs (b^2) + abs (-(b^2)))/2 = b^2) (b^2 < b)) := by
  rw [abs_neg, abs_neg, abs_of_pos hb, abs_of_nonneg (sq_nonneg _)]
  constructor
  . ring
  constructor
  . ring
  . nlinarith

end
end QuantumConvexHullTesting.Compilers
