import Snowflake.Main

/-! Naor's Question 38 with the universal constant quantified first. -/
open MeasureTheory
open scoped ENNReal

namespace Snowflake

theorem question38 :
    ∃ D : ℝ, 1 ≤ D ∧
      ∀ (p w : ℝ), 1 ≤ p → 0 < w → w < 1 →
      ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
        [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
        (μ : Measure X) [IsProbabilityMeasure μ],
      ∃ f : X → X, (∀ x y : X, ‖f x - f y‖ ≤ D * ‖x - y‖ ^ w) ∧
        (∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (p * w)) ∂μ ∂μ) ≤
          ∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖f x - f y‖ ^ p) ∂μ ∂μ := by
  refine ⟨3, by norm_num, ?_⟩
  intro p w hp hw hw1 X _ _ _ _ _ _ μ _
  exact average_snowflake μ hp hw hw1

end Snowflake
