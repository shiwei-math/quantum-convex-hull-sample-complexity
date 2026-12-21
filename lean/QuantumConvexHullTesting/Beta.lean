import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Conditional expectations over the Haar cap, in the parameter h = d+2. -/
namespace QuantumConvexHullTesting.Beta
open MeasureTheory
noncomputable section

def density (d : Nat) (x : Real) := ((d:Real)+1) * (1-x)^d
def cap (f : Real -> Real) : Real := intervalIntegral f (1/2) 1 volume
def expectation (d : Nat) (f : Real -> Real) : Real :=
  cap (fun x => f x * density d x) / cap (density d)

theorem cap_power (d : Nat) :
    cap (fun x => (1-x)^d) = (1/2:Real)^(d+1) / (d+1) := by
  unfold cap
  rw [intervalIntegral.integral_comp_sub_left (fun x => x^d) 1, integral_pow]
  norm_num

theorem cap_probability (d : Nat) : cap (density d) = (1/2:Real)^(d+1) := by
  unfold cap density
  rw [intervalIntegral.integral_const_mul]
  change ((d:Real)+1)*cap (fun x => (1-x)^d) = _
  rw [cap_power]
  field_simp

theorem cap_mean (d : Nat) :
    expectation d (fun x => x) = ((d:Real)+2+1)/(2*(d+2)) := by
  have e : (fun x => x * density d x) =
      (fun x : Real => (d+1:Real)*((1-x)^d - (1-x)^(d+1))) := by
    funext x
    unfold density
    ring
  have h1 : Continuous (fun x : Real => (1-x)^d) := by fun_prop
  have h2 : Continuous (fun x : Real => (1-x)^(d+1)) := by fun_prop
  rw [expectation, e, cap_probability]
  unfold cap
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
  change ((d:Real)+1) * (cap (fun x => (1-x)^d) - cap (fun x => (1-x)^(d+1))) / _ = _
  rw [cap_power, cap_power, Nat.cast_add_one, pow_succ _ (d+1)]
  field_simp
  ring

theorem root_chord {x : Real} (hl : 1/2 <= x) (hu : x <= 1) :
    (x-1/2)/2 <= Real.sqrt x - 1/Real.sqrt 2 := by
  have e : 1/Real.sqrt 2 = Real.sqrt (1/2) := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  rw [e]
  have h := Real.sqrt_le_sqrt hl
  have k := (Real.sqrt_le_iff.mpr (And.intro zero_le_one (by simpa using hu)))
  nlinarith [mul_nonneg (sub_nonneg.mpr h)
    (show 0 <= 2 - Real.sqrt x - Real.sqrt (1/2) by linarith),
    Real.sq_sqrt (show 0 <= x by linarith), Real.sq_sqrt (show (0:Real) <= 1/2 by norm_num)]

theorem root_expectation (d : Nat) :
    And (1/Real.sqrt 2 + 1/(4*((d:Real)+2)) <= expectation d Real.sqrt)
      (expectation d Real.sqrt <= 1) := by
  let c := 1/Real.sqrt 2 - 1/4
  let w := density d
  have hw : Continuous w := by unfold w density; fun_prop
  have hp : 0 < cap w := by rw [show w = density d from rfl, cap_probability]; positivity
  have hd : forall x, x <= 1 -> 0 <= w x := by
    intro x hx
    exact mul_nonneg (by positivity : 0 <= (d:Real)+1) (pow_nonneg (sub_nonneg.mpr hx) d)
  have I : IntervalIntegrable (fun x => Real.sqrt x * w x) volume (1/2) 1 :=
    (Real.continuous_sqrt.mul hw).intervalIntegrable _ _
  have ha : Continuous (fun x => x*w x) := by fun_prop
  have hb : Continuous (fun x => c*w x + (x*w x)/2) := by fun_prop
  have a : cap (fun x => c*w x + (x*w x)/2) <= cap (fun x => Real.sqrt x * w x) := by
    apply intervalIntegral.integral_mono_on (by norm_num) (hb.intervalIntegrable _ _) I
    intro x hx
    have h : c + x/2 <= Real.sqrt x := by unfold c; linarith [root_chord hx.1 hx.2]
    convert mul_le_mul_of_nonneg_right h (hd x hx.2) using 1
    ring
  have b : cap (fun x => Real.sqrt x * w x) <= cap w := by
    apply intervalIntegral.integral_mono_on (by norm_num) I (hw.intervalIntegrable _ _)
    intro x hx
    exact mul_le_of_le_one_left (hd x hx.2)
      (Real.sqrt_le_iff.mpr (And.intro zero_le_one (by simpa using hx.2)))
  have eq : cap (fun x => c*w x + (x*w x)/2) / cap w =
      c + expectation d (fun x => x) / 2 := by
    have h1 : Continuous (fun x => c*w x) := by fun_prop
    have h2 : Continuous (fun x => x*w x/2) := by fun_prop
    change _ = c + cap (fun x => x*w x) / cap w / 2
    unfold cap at *
    rw [intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_div]
    field_simp
  constructor
  . refine le_trans ?_ (div_le_div_of_nonneg_right a hp.le)
    rw [eq, cap_mean]
    unfold c
    apply le_of_eq
    field_simp
    ring
  . exact (div_le_div_of_nonneg_right b hp.le).trans_eq (div_self hp.ne')

theorem sinc_loss {t : Real} (ht : 0 < t) : 1 - Real.sin t / t <= t^2/6 := by
  field_simp
  linarith [Real.sin_ge_sub_cube ht.le]

theorem phase_bound (d : Nat) {t : Real} (ht : 0 < t)
    (phase : Real.sin t / t = 1/(Real.sqrt 2 * expectation d Real.sqrt)) :
    Real.sqrt (3/(2*((d:Real)+2))) <= t := by
  let m := expectation d Real.sqrt
  have hl : 1/Real.sqrt 2 + 1/(4*((d:Real)+2)) <= m := (root_expectation d).1
  have hu : m <= 1 := (root_expectation d).2
  have hp : 0 < m := lt_of_lt_of_le (by positivity) hl
  have h : 1 - 1/(Real.sqrt 2 * m) <= t^2/6 := by
    simpa only [phase] using sinc_loss ht
  have he : (1 - 1/(Real.sqrt 2 * m))*m = m - 1/Real.sqrt 2 := by field_simp
  have b : 1/(4*((d:Real)+2)) <= t^2/6 := by
    linarith [mul_le_mul_of_nonneg_right h hp.le,
      mul_le_mul_of_nonneg_left hu (sq_nonneg t)]
  rw [Real.sqrt_le_iff]
  refine And.intro ht.le ?_
  field_simp at b
  field_simp
  linarith

end
end QuantumConvexHullTesting.Beta
