import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! Three half-spin products and the scalar witness argument. -/
namespace QuantumConvexHullTesting.Orbits
open Finset
noncomputable section

def rise (a k : Nat) : Real := (range k).prod fun i => ((a+i:Nat):Real)

private theorem rise_add (a k l : Nat) :
    rise a (k+l) = rise a k * rise (a+k) l := by
  simp only [rise, prod_range_add, Nat.add_assoc]

private theorem rise_pos {a : Nat} (ha : 0 < a) (k : Nat) : 0 < rise a k :=
  prod_pos fun i _ => by positivity

def betaRow (j p : Nat) : Real :=
  (range p).prod fun i => ((j+i:Nat):Real) / ((2*j+i:Nat):Real)
def tailRow (j p : Nat) : Real :=
  (Ico j (2*j)).prod fun i => (i:Real) / ((p+i:Nat):Real)

/-- Split one rising product in two different places. -/
theorem beta_row {j : Nat} (hj : 0 < j) (p : Nat) : betaRow j p = tailRow j p := by
  rw [betaRow, tailRow, prod_Ico_eq_prod_range, show 2*j-j = j by omega,
    prod_div_distrib, prod_div_distrib]
  simp only [<- Nat.add_assoc]
  change rise j p / rise (2*j) p = rise j j / rise (p+j) j
  apply (div_eq_div_iff (rise_pos (by omega : 0 < 2*j) p).ne'
    (rise_pos (by omega : 0 < p+j) j).ne').mpr
  rw [Nat.add_comm p j, <- rise_add, two_mul, <- rise_add, Nat.add_comm p j]

def betaProduct (n p : Nat) : Real := (Ico 1 n).prod fun j => betaRow j p
def tailProduct (n p : Nat) : Real := (range n).prod fun j => tailRow j p
def weylProduct (n p : Nat) : Real :=
  (Icc 1 n).prod fun i => (Icc (i+1) n).prod fun j =>
    ((2*n-i-j:Nat):Real) / ((p+(2*n-i-j):Nat):Real)

theorem beta_tail (n p : Nat) : betaProduct n p = tailProduct n p := by
  by_cases hn : 0 < n
  . rw [betaProduct, tailProduct, prod_range_eq_mul_Ico _ hn,
      show tailRow 0 p = 1 by simp [tailRow], one_mul]
    exact prod_congr rfl fun j hj => beta_row (mem_Ico.mp hj).1 p
  . have : n = 0 := by omega
    simp [betaProduct, tailProduct, this]

private theorem reverse_interval (a n : Nat) (f : Nat -> Real) (ha : a <= n) :
    (Icc (a+1) n).prod f = (range (n-a)).prod (fun k => f (n-k)) := by
  rw [<- Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range,
    show n+1-(a+1) = n-a by omega, <- prod_range_reflect]
  apply prod_congr rfl
  intro k hk
  have := mem_range.mp hk
  congr 1
  omega

theorem weyl_tail (n p : Nat) : weylProduct n p = tailProduct n p := by
  unfold weylProduct tailProduct
  rw [reverse_interval 0 n _ (Nat.zero_le _), Nat.sub_zero]
  apply prod_congr rfl
  intro j hj
  have h := mem_range.mp hj
  rw [reverse_interval (n-j) n _ (by omega), show n-(n-j) = j by omega, tailRow,
    prod_Ico_eq_prod_range, show 2*j-j = j by omega]
  apply prod_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show 2*n-(n-j)-(n-i) = j+i by omega]

private theorem product_bound {f g : Nat -> Real} (m : Nat)
    (hf : forall i, i < m -> 0 <= f i) (hg : forall i, i < m -> f i <= g i) :
    (range m).prod f <= (range m).prod g := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, prod_range_succ]
    apply mul_le_mul (ih (fun i hi => hf i (by omega)) (fun i hi => hg i (by omega)))
      (hg _ (by omega)) (hf _ (by omega))
    exact prod_nonneg fun i hi => (hf i (by have := mem_range.mp hi; omega)).trans
      (hg i (by have := mem_range.mp hi; omega))

theorem orbit_bound (n : Nat) {p : Nat} (hp : 0 < p) :
    weylProduct n p <= (2*(n:Real)/p)^(n*(n-1)/2) := by
  rw [weyl_tail, tailProduct, <- sum_range_id, <- prod_pow_eq_pow_sum]
  apply product_bound
  . intro j _
    exact prod_nonneg (fun i _ => by positivity)
  intro j hj
  rw [tailRow, prod_Ico_eq_prod_range, show 2*j-j = j by omega]
  change _ <= (2*(n:Real)/p) ^ j
  have e : (2*(n:Real)/p) ^ j = (range j).prod (fun _ => 2*(n:Real)/p) := by rw [prod_const, card_range]
  rw [e]
  apply product_bound
  . intro i _
    positivity
  intro i hi
  have h : ((j+i:Nat):Real) <= 2*n := by exact_mod_cast (by omega : j+i <= 2*n)
  apply le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity : (0:Real) < p)
    (show (p:Real) <= ((p+(j+i):Nat):Real) by exact_mod_cast Nat.le_add_right p (j+i)))
  exact div_le_div_of_nonneg_right h (by positivity)

theorem witness_contraction {s a : Real} (hs : 0 <= s) (ha : 0 < a) :
    s-a <= s^2/(s+a) := by
  have hd := add_pos_of_nonneg_of_pos hs ha
  apply le_of_mul_le_mul_right _ hd
  rw [show s^2/(s+a)*(s+a) = s^2 by field_simp]
  nlinarith [sq_nonneg a]

theorem witness_sum {I : Type} [Fintype I] {s : I -> Real} {a : Real}
    (hs : forall i, 0 <= s i) (ha : 0 < a) :
    univ.sum s - Fintype.card I * a <= univ.sum (fun i => s i^2/(s i+a)) := by
  have h := sum_le_sum (s := univ) (fun i _ => witness_contraction (hs i) ha)
  simpa only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] using h

/-- The quotient alone has no such lower bound at small eigenvalues. -/
theorem small_eigenvalue :
    (1/4:Real) / (1/4 + 1/4) < 1-1/4 := by norm_num

def binaryFidelity (p q : Real) : Real :=
  (Real.sqrt (p*q) + Real.sqrt ((1-p)*(1-q)))^2

theorem witness_fidelity {p q z : Real}
    (hp : And (0 <= p) (p <= 1)) (hq : And (0 <= q) (q <= 1))
    (yes : 1-z <= p) (no : q <= z) : binaryFidelity p q <= 4*z := by
  have hz := hq.1.trans no
  have a := Real.sqrt_le_sqrt ((mul_le_of_le_one_left hq.1 hp.2).trans no)
  have b := Real.sqrt_le_sqrt ((mul_le_of_le_one_right (sub_nonneg.mpr hp.2)
    (sub_le_self (1:Real) hq.1)).trans (show 1-p <= z by linarith))
  unfold binaryFidelity
  have h := add_le_add a b
  have u := Real.sqrt_nonneg (p*q)
  have v := Real.sqrt_nonneg ((1-p)*(1-q))
  nlinarith [Real.sq_sqrt hz, mul_self_le_mul_self (add_nonneg u v) h]

end
end QuantumConvexHullTesting.Orbits
