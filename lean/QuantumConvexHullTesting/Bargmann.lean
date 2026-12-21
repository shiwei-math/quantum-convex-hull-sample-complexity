import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring

/-! Formal coefficients of a Gaussian, before Fock normalization. -/
namespace QuantumConvexHullTesting.Bargmann
open PowerSeries
noncomputable section

def exponent (a b : Complex) : PowerSeries Complex :=
  C (a/2) * X^2 + C b * X

def gaussian (a b c : Complex) : PowerSeries Complex :=
  C c * (PowerSeries.exp Complex).subst (exponent a b)

theorem exponent_derivative (a b : Complex) :
    derivative (exponent a b) = C b + C a * X := by
  have h : C (a/2) + C (a/2) = C a := by
    rw [<- map_add]
    congr 1
    ring
  simp only [exponent, pow_two, map_add, Derivation.leibniz, derivative_C, derivative_X,
    smul_eq_mul, mul_zero, mul_one, add_zero]
  rw [<- h]
  ring

theorem gaussian_derivative (a b c : Complex) :
    derivative (gaussian a b c) =
      C b * gaussian a b c + C a * (X * gaussian a b c) := by
  have h : HasSubst (exponent a b) := by
    apply HasSubst.of_constantCoeff_zero'
    simp [exponent]
  unfold gaussian
  rw [Derivation.leibniz, derivative_C, derivative_subst h, derivative_exp,
    exponent_derivative, smul_eq_mul, smul_eq_mul]
  ring

theorem first_coefficient (a b c : Complex) :
    coeff 1 (gaussian a b c) = b * coeff 0 (gaussian a b c) := by
  have h := congrArg (coeff 0) (gaussian_derivative a b c)
  rw [coeff_derivative, map_add, coeff_C_mul, coeff_C_mul, coeff_zero_X_mul] at h
  simpa using h

theorem coefficient_recurrence (a b c : Complex) {j : Nat} (hj : 2 <= j) :
    (j:Complex) * coeff j (gaussian a b c) =
      b * coeff (j-1) (gaussian a b c) + a * coeff (j-2) (gaussian a b c) := by
  have h := congrArg (coeff (j-2+1)) (gaussian_derivative a b c)
  rw [coeff_derivative, map_add, coeff_C_mul, coeff_C_mul, coeff_succ_X_mul,
    <- Nat.cast_add_one, show j-2+1+1 = j by omega, show j-2+1 = j-1 by omega] at h
  rw [mul_comm]
  exact h

end
end QuantumConvexHullTesting.Bargmann
