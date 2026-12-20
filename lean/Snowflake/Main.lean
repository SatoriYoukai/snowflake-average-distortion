import Snowflake.Upper
import Snowflake.Triple
import Snowflake.Average
import Snowflake.Infinite
import Snowflake.Select

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace Snowflake

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {p w : ℝ}
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable (μ : Measure X) [IsProbabilityMeasure μ]

/-- A radial map into the original space realizes average snowflake distortion at most three. -/
theorem average_snowflake (hp : 1 ≤ p) (hw : 0 < w) (hw1 : w < 1) :
    ∃ f : X → X, (∀ x y : X, ‖f x - f y‖ ≤ 3 * ‖x - y‖ ^ w) ∧
      (∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (p * w)) ∂μ ∂μ) ≤
        ∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖f x - f y‖ ^ p) ∂μ ∂μ := by
  have hcenter : ∃ z : X, (∫⁻ x, ∫⁻ y, input p w x y ∂μ ∂μ) ≤
      ∫⁻ x, ∫⁻ y, output p w z x y ∂μ ∂μ := by
    by_cases ht : (∫⁻ x, ∫⁻ y, input p w x y ∂μ ∂μ) = ∞
    · refine ⟨0, ?_⟩
      rw [infinite μ hp hw ht 0]
      exact le_top
    · exact select_center μ (average μ (triple hp hw)) ht
  obtain ⟨z, hz⟩ := hcenter
  let f : X → X := fun x => (3 / 2 : ℝ) • radial w z x
  have hnorm (x y : X) : ‖f x - f y‖ = (3 / 2 : ℝ) * ‖radial w z x - radial w z y‖ := by
    dsimp [f]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  refine ⟨f, ?_, ?_⟩
  · intro x y
    rw [hnorm]
    calc
      (3 / 2 : ℝ) * ‖radial w z x - radial w z y‖ ≤ (3 / 2 : ℝ) * (2 * ‖x - y‖ ^ w) :=
        mul_le_mul_of_nonneg_left (radial_upper hw hw1 z x y) (by norm_num)
      _ = 3 * ‖x - y‖ ^ w := by ring
  · simpa only [input, output, hnorm] using hz

end Snowflake
