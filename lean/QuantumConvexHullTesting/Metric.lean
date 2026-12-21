import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Field

/-! Variational metric and the scalar steps of the one-bit estimate. -/
namespace QuantumConvexHullTesting.Metric
open Finset
noncomputable section

variable {I : Type} [Fintype I]

def quadratic (w x : I -> Real) : Real :=
  univ.sum fun i => x i ^ 2 / w i

def dual (w x h : I -> Real) : Real :=
  univ.sum fun i => 2 * x i * h i - w i * h i ^ 2

theorem complete_square {w : I -> Real} (hw : forall i, 0 < w i) (x h : I -> Real) :
    quadratic w x - dual w x h =
      univ.sum (fun i => w i * (h i - x i / w i) ^ 2) := by
  unfold quadratic dual
  rw [<- sum_sub_distrib]
  refine sum_congr rfl ?_
  intro i _
  have hi := hw i
  field_simp
  ring

theorem dual_max {w : I -> Real} (hw : forall i, 0 < w i) (x : I -> Real) :
    IsGreatest (Set.range (dual w x)) (quadratic w x) := by
  constructor
  . refine Exists.intro (fun i => x i / w i) ?_
    exact (sub_eq_zero.mp (by simpa using complete_square hw x (fun i => x i / w i))).symm
  . intro z hz
    cases hz with
    | intro h e =>
      subst z
      apply sub_nonneg.mp
      rw [complete_square hw]
      exact sum_nonneg fun i _ => mul_nonneg (hw i).le (sq_nonneg _)

theorem variational_formula {w : I -> Real} (hw : forall i, 0 < w i) (x : I -> Real) :
    quadratic w x = sSup (Set.range (dual w x)) := (dual_max hw x).csSup_eq.symm

theorem metric_scaling {w v : I -> Real} {c : Real} (hw : forall i, 0 < w i)
    (hc : 0 < c) (h : forall i, w i / c <= v i) (x : I -> Real) :
    quadratic v x <= c * quadratic w x := by
  unfold quadratic
  rw [mul_sum]
  refine sum_le_sum ?_
  intro i _
  calc
    _ <= x i ^ 2 / (w i / c) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (div_pos (hw i) hc) (h i)
    _ = _ := by rw [div_div_eq_mul_div]; ring

/-- A pair of real coordinates for each matrix entry. True means imaginary. -/
abbrev Entries (I : Type) := (Prod (Prod I I) Bool) -> Real

def symmetricWeights (p : I -> Real) (u : Prod (Prod I I) Bool) : Real :=
  (p u.1.1 + p u.1.2) / 2

def hermitian (x : Entries I) : Prop :=
  forall i j b, x ((j,i),b) = if b then - x ((i,j),b) else x ((i,j),b)

theorem hermitian_variational {p : I -> Real} (hp : forall i, 0 < p i)
    {x : Entries I} (hx : hermitian x) :
    quadratic (symmetricWeights p) x =
      sSup (Set.image (dual (symmetricWeights p) x) {h | hermitian h}) := by
  have hp' : forall u, 0 < symmetricWeights p u :=
    fun u => div_pos (add_pos (hp _) (hp _)) (by norm_num)
  apply Eq.symm
  apply IsGreatest.csSup_eq
  constructor
  . refine Exists.intro (fun u => x u / symmetricWeights p u) (And.intro ?_ ?_)
    . intro i j b
      cases b <;> simp only [symmetricWeights, hx i j, Bool.false_eq_true, ite_false,
        ite_true, neg_div] <;> rw [add_comm (p j)]
    . exact (sub_eq_zero.mp
        (by simpa using complete_square hp' x (fun u => x u / symmetricWeights p u))).symm
  . intro z hz
    cases hz with
    | intro h e =>
      rw [<- e.2]
      exact (dual_max hp' x).2 (Set.mem_range_self h)

theorem eigenbasis_scaling {p v : I -> Real} {c : Real} (hp : forall i, 0 < p i)
    (hc : 0 < c) (h : forall i, p i / c <= v i) (x : Entries I) :
    quadratic (symmetricWeights v) x <= c * quadratic (symmetricWeights p) x := by
  apply metric_scaling (fun u => div_pos (add_pos (hp _) (hp _)) (by norm_num)) hc
  intro u
  unfold symmetricWeights
  rw [div_right_comm, add_div]
  exact div_le_div_of_nonneg_right (add_le_add (h _) (h _)) (by norm_num)

theorem diagonal_trace_bound {p : I -> Real} (hp : forall i, 0 < p i)
    (ht : univ.sum p = 1) (x : I -> Real) :
    (univ.sum (fun i => abs (x i))) ^ 2 <= quadratic p x := by
  let a := univ.sum (fun i => abs (x i))
  have h := (dual_max hp (fun i => abs (x i))).2
    (Set.mem_range_self (fun _ => a))
  change dual p (fun i => abs (x i)) (fun _ => a) <= _ at h
  unfold dual quadratic at h
  simp only [sum_sub_distrib, <- sum_mul, <- mul_sum, ht, sq_abs] at h
  change a ^ 2 <= _
  change 2 * a * a - 1 * a ^ 2 <= quadratic p x at h
  linarith

/-- Count pairs by the position of a distinguished success. -/
theorem count_convolution (n j r : Nat) :
    (range (n+1)).sum (fun k => k.choose j * (n-k).choose r) =
      (n+1).choose (j+r+1) := by
  induction n generalizing r with
  | zero =>
    cases j <;> cases r <;> simp [Nat.choose]
  | succ n ih =>
    rw [sum_range_succ]
    cases r with
    | zero =>
      have a := ih 0
      simp only [Nat.choose_zero_right, mul_one, Nat.add_zero] at a
      simp only [Nat.choose_zero_right, mul_one, Nat.add_zero, a]
      rw [Nat.choose_succ_succ' (n+1) j, add_comm]
    | succ r =>
      have he : (range (n+1)).sum (fun k => k.choose j * (n+1-k).choose (r+1)) =
          (range (n+1)).sum (fun k => k.choose j * (n-k).choose r) +
          (range (n+1)).sum (fun k => k.choose j * (n-k).choose (r+1)) := by
        rw [<- sum_add_distrib]
        refine sum_congr rfl ?_
        intro k hk
        have := mem_range.mp hk
        rw [show n+1-k = n-k+1 by omega, Nat.choose_succ_succ', mul_add]
      rw [he, ih, ih, Nat.sub_self, Nat.choose_zero_succ, mul_zero, add_zero,
          <- Nat.add_assoc j r 1]
      exact (Nat.choose_succ_succ' _ _).symm

theorem hypergeometric_uniform {T j : Nat} (hj : j <= T) :
    (range (2*T+1)).sum (fun k =>
      ((k.choose j : Real) * (2*T-k).choose (T-j)) /
        ((2*(T:Real)+1) * (2*T).choose T)) = 1 / ((T:Real)+1) := by
  rw [<- sum_div]
  have e := count_convolution (2*T) j (T-j)
  rw [Nat.add_sub_of_le hj] at e
  have h : (range (2*T+1)).sum (fun k =>
       (k.choose j : Real) * (2*T-k).choose (T-j)) = (2*T+1).choose (T+1) := by
    exact_mod_cast e
  rw [h]
  have pos : (0:Real) < (2*T).choose T := by exact_mod_cast Nat.choose_pos (by omega : T <= 2*T)
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  rw [one_mul]
  exact_mod_cast (Nat.add_one_mul_choose_eq (2*T) T).symm

/-- Optimize the scalar parameter in the logarithmic tangent estimate. -/
theorem pgm_tangent {d m : Real} (hm : 0 < m)
    (bound : forall u : Real, 0 < u -> d <= u*m-1-Real.log u) :
    d <= Real.log m := by
  have h := bound (1/m) (by positivity)
  rw [show 1/m*m = 1 by field_simp, one_div, Real.log_inv] at h
  simpa using h

theorem count_entropy_cost (T : Nat) :
    Real.log ((2*(T:Real)+1)/(T+1)) <= Real.log 2 := by
  apply Real.log_le_log (by positivity)
  field_simp
  linarith

def binaryKL (p q : Real) : Real :=
  p * Real.log (p/q) + (1-p) * Real.log ((1-p)/(1-q))

theorem hellinger_term {p q : Real} (hp : 0 <= p) (hq : 0 <= q)
    (hs : 0 < p -> 0 < q) :
    (Real.sqrt p - Real.sqrt q)^2 <= p * Real.log (p/q) - p + q := by
  rcases hp.eq_or_lt with e | hp'
  . subst p
    simp [Real.sq_sqrt hq]
  have hq' := hs hp'
  have sp := Real.sqrt_pos.mpr hp'
  have sq := Real.sqrt_pos.mpr hq'
  have h := Real.log_le_sub_one_of_pos (div_pos sq sp)
  rw [Real.log_div sq.ne' sp.ne', Real.log_sqrt hq, Real.log_sqrt hp] at h
  have ha := mul_le_mul_of_nonneg_left h hp
  have he : p * (Real.sqrt q / Real.sqrt p) = Real.sqrt p * Real.sqrt q := by
    rw [<- mul_div_assoc, div_eq_iff sp.ne']
    nlinarith [congrArg (fun t => t * Real.sqrt q) (Real.sq_sqrt hp)]
  rw [mul_sub, mul_sub, he] at ha
  rw [Real.log_div hp'.ne' hq'.ne']
  nlinarith [Real.sq_sqrt hp, Real.sq_sqrt hq]

theorem binary_hellinger {p q : Real} (hp : And (0 <= p) (p <= 1))
    (hq : And (0 <= q) (q <= 1)) (hs : 0 < p -> 0 < q) (hf : p < 1 -> q < 1) :
    (Real.sqrt p - Real.sqrt q)^2 <= binaryKL p q := by
  have h := hellinger_term (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hq.2)
    (fun h => sub_pos.mpr (hf (sub_pos.mp h)))
  unfold binaryKL
  linarith [hellinger_term hp.1 hq.1 hs, sq_nonneg (Real.sqrt (1-p) - Real.sqrt (1-q))]

/-- Non-matching support is assigned infinite relative entropy. -/
def extendedKL (p q : Real) : WithTop Real :=
  if And (0 < p -> 0 < q) (p < 1 -> q < 1) then (binaryKL p q : WithTop Real)
  else Top.top

theorem binary_hellinger_extended {p q : Real} (hp : And (0 <= p) (p <= 1))
    (hq : And (0 <= q) (q <= 1)) :
    ((Real.sqrt p - Real.sqrt q)^2 : Real) <= extendedKL p q := by
  unfold extendedKL
  split
  next h => exact WithTop.coe_le_coe.mpr (binary_hellinger hp hq h.1 h.2)
  next => exact le_top

/-- The finite averaging step from the entropy budget to the risk estimate. -/
theorem posterior_gap {w p q : I -> Real} {B : Real} (hw : forall i, 0 <= w i)
    (hp : forall i, And (0 <= p i) (p i <= 1))
    (hq : forall i, And (0 <= q i) (q i <= 1))
    (hs : forall i, 0 < p i -> 0 < q i) (hf : forall i, p i < 1 -> q i < 1)
    (budget : (univ.sum fun i => w i * binaryKL (p i) (q i)) <= B) :
    (univ.sum fun i => w i * abs (p i - q i)) <=
      Real.sqrt (2*(univ.sum fun i => w i * (p i+q i))*B) := by
  let f := fun i => Real.sqrt (w i) * abs (Real.sqrt (p i) - Real.sqrt (q i))
  let g := fun i => Real.sqrt (w i) * (Real.sqrt (p i) + Real.sqrt (q i))
  have e (i : I) : w i * abs (p i - q i) = g i * f i := by
    unfold f g
    rw [mul_mul_mul_comm, <- pow_two, Real.sq_sqrt (hw i)]
    congr 1
    rw [<- abs_of_nonneg (add_nonneg (Real.sqrt_nonneg (p i)) (Real.sqrt_nonneg (q i))),
      <- abs_mul, <- sq_sub_sq, Real.sq_sqrt (hp i).1, Real.sq_sqrt (hq i).1]
  have h1 : (univ.sum fun i => f i ^ 2) <= B := by
    refine le_trans (sum_le_sum ?_) budget
    intro i _
    unfold f
    rw [mul_pow, Real.sq_sqrt (hw i), sq_abs]
    exact mul_le_mul_of_nonneg_left (binary_hellinger (hp i) (hq i) (hs i) (hf i)) (hw i)
  have h2 : (univ.sum fun i => g i ^ 2) <= 2*(univ.sum fun i => w i * (p i+q i)) := by
    rw [mul_sum]
    refine sum_le_sum ?_
    intro i _
    unfold g
    rw [mul_pow, Real.sq_sqrt (hw i), mul_left_comm (2:Real)]
    apply mul_le_mul_of_nonneg_left _ (hw i)
    nlinarith [Real.sq_sqrt (hp i).1, Real.sq_sqrt (hq i).1,
      sq_nonneg (Real.sqrt (p i) - Real.sqrt (q i))]
  simp_rw [e]
  rw [Real.sqrt_mul (le_trans (sum_nonneg fun i _ => sq_nonneg (g i)) h2)]
  exact (Real.sum_mul_le_sqrt_mul_sqrt univ g f).trans
    (mul_le_mul (Real.sqrt_le_sqrt h2) (Real.sqrt_le_sqrt h1)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end
end QuantumConvexHullTesting.Metric
