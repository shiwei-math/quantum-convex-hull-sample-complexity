import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Abel

/-! Coarse-channel inversion and geometric regularization. -/
namespace QuantumConvexHullTesting.Channels
noncomputable section

private theorem cancel_idempotent {R : Type} [Ring R] {A : R} (ha : A*A = A) :
    (2-A)*(1+A) = 2 := by
  rw [sub_mul, mul_add, mul_add, mul_one, mul_one, ha, two_mul]
  abel

/-- Products are compositions in an arbitrary associative real algebra. -/
theorem schmidt_inverse {R : Type} [Ring R] [Algebra Real R] {A B : R}
    (ha : A*A = A) (hb : B*B = B) (hc : A*B = B*A) :
    (2-A)*(2-B)*HSMul.hSMul (1/4:Real) ((1+A)*(1+B)) = 1 := by
  have h : (2-B)*(1+A) = (1+A)*(2-B) := by
    rw [sub_mul, mul_sub, mul_add B, add_mul _ _ B, mul_one, one_mul, hc, two_mul, mul_two]
  rw [mul_smul_comm, <- mul_assoc, mul_assoc (2-A), h, <- mul_assoc,
    cancel_idempotent ha, mul_assoc, cancel_idempotent hb, Algebra.smul_def]
  have e : (2:R) * 2 = algebraMap Real R 4 := by rw [map_ofNat]; norm_num
  rw [e, <- map_mul]
  norm_num

def bPlus (a : Real) := a/(2*a-1)
def bMinus (a : Real) := (1-a)/(2*a-1)

theorem spin_signed_inverse {a : Real} (ha : 81/100 <= a) :
    And (bPlus a - bMinus a = 1) (bPlus a + bMinus a <= 50/31) := by
  have hd : 0 < 2*a-1 := by linarith
  unfold bPlus bMinus
  set d := 2*a-1 with hde
  constructor
  . rw [<- sub_div, div_eq_iff hd.ne']
    linarith
  . rw [<- add_div]
    field_simp
    linarith

theorem spin_nonnegative {a : Real} (ha : 81/100 <= a) (hu : a <= 1) :
    And (0 <= bPlus a) (0 <= bMinus a) := by
  have hd : 0 < 2*a-1 := by linarith
  exact And.intro (div_nonneg (by linarith) hd.le) (div_nonneg (by linarith) hd.le)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace Real E]
abbrev Channel (E : Type) [NormedAddCommGroup E] [NormedSpace Real E] :=
  ContinuousLinearMap (RingHom.id Real) E E

def average (u v : Channel E) (P : E) : E :=
  HSMul.hSMul (1/2:Real) (u P + v P)

def term (u v : Channel E) (P : E) (n : Nat) : E :=
  HSMul.hSMul ((1/2:Real)^(n+1)) ((average u v)^[n] P)

theorem geometric_step (u v : Channel E) (P : E) (n : Nat) :
    HSMul.hSMul (4:Real) (term u v P (n+1)) = u (term u v P n) + v (term u v P n) := by
  unfold term
  rw [Function.iterate_succ_apply', average, map_smul, map_smul, <- smul_add,
    smul_smul, smul_smul]
  congr 1
  rw [pow_succ (1/2:Real) (n+1)]
  ring

theorem geometric_summable [CompleteSpace E] (u v : Channel E) (P : E)
    {M : Real} (bounded : forall n : Nat, norm ((average u v)^[n] P) <= M) :
    Summable (term u v P) := by
  have h := summable_geometric_of_lt_one (by norm_num : (0:Real) <= 1/2)
    (by norm_num : (1/2:Real) < 1)
  have hs : Summable (fun n : Nat => (1/2:Real)^(n+1) * M) :=
    (summable_nat_add_iff 1).mpr (h.mul_right M)
  apply Summable.of_norm_bounded hs
  intro n
  rw [term, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (bounded n) (by positivity)

variable [PartialOrder E] [IsOrderedAddMonoid E] [OrderClosedTopology E] [PosSMulMono Real E]

/-- Order comparison holds on any ordered normed real space, provided
the displayed geometric series converges to the proposed update. -/
theorem channel_domination {u v : Channel E} {P Q : E}
    (hu : forall x, 0 <= x -> 0 <= u x) (hv : forall x, 0 <= x -> 0 <= v x)
    (hp : 0 <= P) (hq : HasSum (term u v P) Q) :
    And (HSMul.hSMul (1/2:Real) P <= Q)
      (And (u Q <= HSMul.hSMul (4:Real) Q) (v Q <= HSMul.hSMul (4:Real) Q)) := by
  have pos : forall n, 0 <= term u v P n := by
    intro n
    unfold term
    refine smul_nonneg (by positivity) ?_
    induction n with
    | zero => exact hp
    | succ n ih =>
      rw [Function.iterate_succ_apply', average]
      exact smul_nonneg (by norm_num) (add_nonneg (hu _ ih) (hv _ ih))
  have shift : HasSum (fun n => term u v P (n+1)) (Q - term u v P 0) := by
    rw [hasSum_nat_add_iff]
    simpa using hq
  have lower : term u v P 0 <= Q :=
    sub_nonneg.mp (shift.nonneg (fun n => pos (n+1)))
  have cap : HSMul.hSMul (4:Real) (Q - term u v P 0) <= HSMul.hSMul (4:Real) Q :=
    smul_le_smul_of_nonneg_left (sub_le_self _ (pos 0)) (by norm_num)
  constructor
  . simpa [term] using lower
  constructor
  . refine le_trans (hasSum_le ?_ (u.hasSum hq) (shift.const_smul (4:Real))) cap
    intro n
    rw [geometric_step]
    exact le_add_of_nonneg_right (hv _ (pos n))
  . refine le_trans (hasSum_le ?_ (v.hasSum hq) (shift.const_smul (4:Real))) cap
    intro n
    rw [geometric_step]
    exact le_add_of_nonneg_left (hu _ (pos n))

theorem geometric_update [CompleteSpace E] {u v : Channel E} {P : E}
    (hu : forall x, 0 <= x -> 0 <= u x) (hv : forall x, 0 <= x -> 0 <= v x)
    (hp : 0 <= P) {M : Real} (bounded : forall n : Nat, norm ((average u v)^[n] P) <= M) :
    let Q := tsum (term u v P)
    And (HSMul.hSMul (1/2:Real) P <= Q)
      (And (u Q <= HSMul.hSMul (4:Real) Q) (v Q <= HSMul.hSMul (4:Real) Q)) :=
  channel_domination hu hv hp (geometric_summable u v P bounded).hasSum

end
end QuantumConvexHullTesting.Channels
