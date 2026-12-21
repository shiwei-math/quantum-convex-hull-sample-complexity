import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.LinearCombination

/-! The quotient, signed correction, thinning, and two infinite tails. -/
namespace QuantumConvexHullTesting.Moments
open Finset
noncomputable section

theorem markov_quotient {M R h : Real} (hr : 4*h^2 <= R)
    (hm : M <= 3 + (2*h^2/R)*M) : M <= 6 := by
  by_cases hp : 0 < R
  . have hc : 2*h^2/R <= 1/2 := by field_simp; linarith
    by_contra! hn
    linarith [mul_le_mul_of_nonneg_right hc (by linarith : 0 <= M)]
  . have hz : R = 0 := by nlinarith
    simp [hz] at hm
    linarith

theorem lagrange_weight {s : Real} (hs : 0 < s) (j : Nat) :
    ((1+s)*j/s)^j / j.factorial <= (Real.exp 1 * (1+s)/s)^j := by
  have h := Real.pow_div_factorial_le_exp (j:Real) (show (0:Real) <= j by positivity) j
  have he : Real.exp j = Real.exp 1 ^ j := by rw [<- Real.exp_nat_mul, mul_one]
  rw [he] at h
  calc
    _ = ((1+s)/s)^j * ((j:Real)^j / j.factorial) := by
      rw [show (1+s)*j/s = ((1+s)/s)*j by ring, mul_pow, mul_div_assoc]
    _ <= ((1+s)/s)^j * Real.exp 1 ^ j :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [<- mul_pow]; congr 1; ring

/-- The representation is only needed on the constant test. -/
theorem correction_mass {I : Type} [Fintype I] (plus minus tr : I -> Real)
    (L : (I -> Real) -> Real) {eta : Real}
    (hL : L (fun _ => 1) = 0)
    (eval : L (fun _ => 1) = univ.sum fun i => (plus i - minus i)*1)
    (hp : forall i, 0 <= plus i) (hm : forall i, 0 <= minus i)
    (ht : forall i, 0 <= tr i)
    (cost : (univ.sum fun i => (1+tr i)*(plus i + minus i)) <= eta) :
    And (univ.sum plus = univ.sum minus) (univ.sum plus <= eta/2) := by
  simp only [mul_one, sum_sub_distrib, hL] at eval
  have h : univ.sum plus + univ.sum minus <= eta := by
    rw [<- sum_add_distrib]
    apply le_trans _ cost
    refine sum_le_sum ?_
    intro i _
    exact le_mul_of_one_le_left (add_nonneg (hp i) (hm i)) (by linarith [ht i])
  constructor <;> linarith

theorem corrected_moment {p m u v mass : Real} (h : m - p = u - v) :
    (p+u)/(1+mass) = (m+v)/(1+mass) := by rw [show p+u = m+v by linarith]

theorem thinning (t j : Nat) (eta : Real) :
    (Icc j t).sum (fun s => (t.choose s : Real) * eta^s * (1-eta)^(t-s) * s.choose j) =
      (t.choose j : Real) * eta^j := by
  by_cases hj : j <= t
  . rw [<- Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range,
      show t+1-j = t-j+1 by omega]
    calc
      _ = (t.choose j : Real)*eta^j * (eta + (1-eta))^(t-j) := by
        rw [add_pow, mul_sum]
        refine sum_congr rfl ?_
        intro k _
        have a : (t.choose (j+k) : Real) * (j+k).choose j =
            (t.choose j : Real) * (t-j).choose k := by
          exact_mod_cast (by simpa using
            (Nat.choose_mul (n := t) (Nat.le_add_right j k)))
        rw [pow_add, Nat.sub_add_eq]
        linear_combination eta^j * eta^k * (1-eta)^(t-j-k) * a
      _ = _ := by simp
  . simp [Icc_eq_empty_of_lt (Nat.lt_of_not_ge hj), Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hj)]

theorem reserve_thinning (t j : Nat) {eta : Real} (he : 0 < eta) (N lam : Real) :
    (Icc j t).sum (fun s => (t.choose s : Real) * eta^s * (1-eta)^(t-s) *
      s.choose j * (N * (lam/eta)^2)^j) = (t.choose j : Real) * (N*lam^2/eta)^j := by
  rw [<- sum_mul, thinning, mul_assoc, <- mul_pow]
  have e : eta * (N * (lam/eta)^2) = N*lam^2/eta := by field_simp
  rw [e]

theorem reserve_majorant (t j : Nat) {eta N : Real} (he : 0 < eta) (hn : 0 <= N)
    (lam : Real) :
    (t.choose j : Real) * (N*lam^2/eta)^j <= (t*N*lam^2/eta)^j / j.factorial := by
  have h : (t.choose j : Real) <= (t:Real)^j / j.factorial := Nat.choose_le_pow_div j t
  apply le_trans (mul_le_mul_of_nonneg_right h (show 0 <= (N*lam^2/eta)^j by positivity))
  rw [div_mul_eq_mul_div, <- mul_pow, <- mul_div_assoc, <- mul_assoc]

def expTerm (x : Real) (k : Nat) := x^k / (k.factorial : Real)

def tail (x : Real) (h : Nat) : Real := tsum fun i => expTerm x (i+(h+1))

theorem summable_tail (x : Real) (h : Nat) :
    Summable (fun i => expTerm x (i+(h+1))) :=
  (summable_nat_add_iff (f := expTerm x) (h+1)).mpr (Real.summable_pow_div_factorial x)

theorem factorial_tail {x : Real} (hx : 0 <= x) (h : Nat) :
    tail x h <= x^(h+1) * Real.exp x / (h+1).factorial := by
  refine le_of_tendsto' (summable_tail x h).hasSum.tendsto_sum_nat ?_
  intro m
  calc
    _ <= (x^(h+1) / ((h+1).factorial : Real)) * (range m).sum (expTerm x) := by
      rw [mul_sum]
      refine sum_le_sum ?_
      intro i _
      unfold expTerm
      rw [div_mul_div_comm, pow_add, mul_comm (x^i)]
      have hfac : ((h+1).factorial : Real) * i.factorial <= (i+(h+1)).factorial := by
        rw [mul_comm]
        exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
    _ <= (x^(h+1) / ((h+1).factorial : Real)) * Real.exp x :=
      mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hx m) (by positivity)
    _ = _ := by ring

theorem dyadic_tail {x : Real} (hx : 0 <= x) (h : Nat) :
    tail x h <= (1/2:Real)^h * Real.exp (2*x) := by
  refine le_of_tendsto' (summable_tail x h).hasSum.tendsto_sum_nat ?_
  intro m
  have a : (range m).sum (fun i => expTerm (2*x) (i+(h+1))) <= Real.exp (2*x) := by
    have b := Real.sum_le_exp_of_nonneg (show 0 <= 2*x by positivity) (h+1+m)
    rw [sum_range_add] at b
    have hn : 0 <= (range (h+1)).sum (fun i => (2*x)^i / (i.factorial : Real)) :=
      sum_nonneg fun i _ => by positivity
    simpa only [expTerm, Nat.add_comm (h+1)] using (le_trans (le_add_of_nonneg_left hn) b)
  apply le_trans _ (mul_le_mul_of_nonneg_left a (show 0 <= (1/2:Real)^h by positivity))
  rw [mul_sum]
  refine sum_le_sum ?_
  intro i _
  have h2 : (1:Real) <= 2^(i+1) := by
    exact_mod_cast (show 1 <= (2:Nat)^(i+1) from Nat.succ_le_of_lt (by positivity))
  have he : (1/2:Real)^h * 2^(i+(h+1)) = 2^(i+1) := by
    rw [show i+(h+1) = h+(i+1) by omega, pow_add, <- mul_assoc, <- mul_pow]
    norm_num
  unfold expTerm
  rw [mul_pow, <- mul_div_assoc, <- mul_assoc, he, mul_div_assoc]
  exact le_mul_of_one_le_left (by positivity) h2

end
end QuantumConvexHullTesting.Moments
