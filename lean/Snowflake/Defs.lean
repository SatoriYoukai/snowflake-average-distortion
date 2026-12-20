import Mathlib

/-! The centered radial power map and the two energies in Question 38. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Snowflake

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def radial (w : ℝ) (z x : X) : X := (‖x - z‖ ^ (w - 1)) • (x - z)

def input (p w : ℝ) (x y : X) : ℝ≥0∞ := ENNReal.ofReal (‖x - y‖ ^ (p * w))

def output (p w : ℝ) (z x y : X) : ℝ≥0∞ :=
  ENNReal.ofReal (((3 / 2 : ℝ) * ‖radial w z x - radial w z y‖) ^ p)

lemma radial_norm {w : ℝ} (hw : 0 < w) (z x : X) :
    ‖radial w z x‖ = ‖x - z‖ ^ w := by
  by_cases h : x - z = 0
  · simp [radial, h, Real.zero_rpow hw.ne']
  have hr := norm_pos_iff.mpr h
  rw [radial, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hr _),
    ← Real.rpow_add_one hr.ne', sub_add_cancel]

end Snowflake
