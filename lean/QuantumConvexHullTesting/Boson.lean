import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compressed creation as a continuous operator on a complex Hilbert space. -/
namespace QuantumConvexHullTesting.Boson
open Finset
noncomputable section

abbrev Head (N : Nat) := EuclideanSpace Complex (Fin N)
abbrev Operator (N : Nat) := ContinuousLinearMap (RingHom.id Complex) (Head N) (Head N)

def shift {n : Nat} (x : Head (n+1)) : Head (n+1) :=
  WithLp.toLp 2 (fun j => Fin.cases (motive := fun _ => Complex) 0 (fun i =>
    (Real.sqrt ((i.val:Real)+1) : Complex) * x i.castSucc) j)

/-- The argument n specifies head dimension n+1. The top input is never read. -/
def creation (n : Nat) : Operator (n+1) :=
  LinearMap.toContinuousLinearMap {
    toFun := shift
    map_add' := by
      intro x y
      ext i : 1
      cases i using Fin.cases <;> simp [shift, mul_add]
    map_smul' := by
      intro c x
      ext i : 1
      cases i using Fin.cases <;> simp [shift, mul_left_comm]
  }

theorem bottom_zero {n : Nat} (x : Head (n+1)) : creation n x 0 = 0 := rfl

theorem creation_entry {n : Nat} (x : Head (n+1)) (i : Fin n) :
    creation n x i.succ = (Real.sqrt ((i.val:Real)+1) : Complex) * x i.castSucc := rfl

theorem energy_entry {n : Nat} (x : Head (n+1)) (i : Fin n) :
    norm (creation n x i.succ)^2 = ((i.val:Real)+1) * norm (x i.castSucc)^2 := by
  rw [creation_entry, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]

theorem energy {n : Nat} (x : Head (n+1)) :
    norm (creation n x)^2 = univ.sum (fun i : Fin n =>
      ((i.val:Real)+1) * norm (x i.castSucc)^2) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, bottom_zero, norm_zero]
  simp only [energy_entry, zero_pow (by decide : Ne 2 0), zero_add]

theorem energy_square {n : Nat} (x : Head (n+2)) :
    norm ((creation (n+1)^2) x)^2 = univ.sum (fun i : Fin n =>
      ((i.val:Real)+2)*((i.val:Real)+1)*norm (x i.castSucc.castSucc)^2) := by
  rw [pow_two (creation (n+1)), mul_apply_eq_comp, energy, Fin.sum_univ_succ,
    Fin.castSucc_zero, bottom_zero, norm_zero, zero_pow (by decide : Ne 2 0), mul_zero, zero_add]
  refine sum_congr rfl ?_
  intro i _
  rw [Fin.castSucc_succ, energy_entry]
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

def ket {N : Nat} (i : Fin N) : Head N := PiLp.single 2 i 1

theorem ket_norm {N : Nat} (i : Fin N) : norm (ket i) = 1 := by
  simp [ket, PiLp.norm_single]

theorem energy_ket {n : Nat} (i : Fin n) :
    norm (creation n (ket i.castSucc))^2 = i.val+1 := by
  rw [energy, sum_eq_single_of_mem i (mem_univ i)]
  . simp [ket]
  . intro j _ h
    simp [ket, h]

theorem square_ket {n : Nat} (i : Fin n) :
    norm ((creation (n+1)^2) (ket i.castSucc.castSucc))^2 =
      ((i.val:Real)+2)*((i.val:Real)+1) := by
  rw [energy_square, sum_eq_single_of_mem i (mem_univ i)]
  . simp [ket]
  . intro j _ h
    simp [ket, h]

private theorem upper {N : Nat} {T : Operator N} {r : Real} (hr : 0 <= r)
    (h : forall x, norm (T x)^2 <= r * norm x^2) : norm T^2 <= r := by
  rw [<- Real.le_sqrt (norm_nonneg _) hr]
  apply T.opNorm_le_bound (Real.sqrt_nonneg _)
  intro x
  have he := Real.sqrt_le_sqrt (h x)
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hr, Real.sqrt_sq (norm_nonneg _)] at he

private theorem lower {N : Nat} (T : Operator N) (i : Fin N) :
    norm (T (ket i))^2 <= norm T^2 := by
  have h := T.le_opNorm (ket i)
  rw [ket_norm, mul_one] at h
  simpa only [pow_two] using mul_self_le_mul_self (norm_nonneg _) h

theorem creation_norm (n : Nat) : norm (creation n)^2 = (n:Real) := by
  apply le_antisymm
  . refine upper (by positivity) ?_
    intro x
    rw [energy, EuclideanSpace.norm_sq_eq x, Fin.sum_univ_castSucc, mul_add, mul_sum]
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    refine sum_le_sum ?_
    intro i _
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt) (sq_nonneg _)
  . cases n with
    | zero => simp
    | succ n =>
      have h := lower (creation (n+1)) (Fin.last n).castSucc
      rw [energy_ket] at h
      simpa using h

theorem square_norm (n : Nat) :
    norm (creation (n+1)^2)^2 = ((n:Real)+1)*n := by
  apply le_antisymm
  . refine upper (by positivity) ?_
    intro x
    rw [energy_square, EuclideanSpace.norm_sq_eq x, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc, mul_add, mul_add, mul_sum]
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    refine sum_le_sum ?_
    intro i _
    have h : (i.val:Real) + 1 <= n := by exact_mod_cast i.isLt
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith) h (by positivity) (by positivity)) (sq_nonneg _)
  . cases n with
    | zero => simp
    | succ n =>
      have h := lower (creation (n+1+1)^2) (Fin.last n).castSucc.castSucc
      rw [square_ket] at h
      simp only [Fin.val_last, Nat.cast_succ] at *
      linarith

theorem head_norms {N : Nat} (hN : 2 <= N) :
    And (norm (creation (N-1))^2 = (N:Real)-1)
      (norm (creation (N-1)^2)^2 = ((N:Real)-1)*((N:Real)-2)) := by
  rw [creation_norm, show N-1 = N-2+1 by omega, square_norm]
  simp only [Nat.cast_add, Nat.cast_sub hN, Nat.cast_ofNat, Nat.cast_one]
  constructor <;> ring

/-- Two extra output levels suffice to compute the unprojected image of |N-1>. -/
theorem missing_projection (n : Nat) :
    And (norm ((creation (n+2)^2) (ket (Fin.last n).castSucc.castSucc))^2 =
          ((n:Real)+1)*(n+2))
      (((n:Real)+1)^2 < ((n:Real)+1)*(n+2)) := by
  constructor
  . rw [square_ket, Fin.val_last]
    ring
  . nlinarith [show (0:Real) <= n by positivity]

end
end QuantumConvexHullTesting.Boson
