import Snowflake.Defs

/-! Choosing a center when the input energy is finite. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace Snowflake

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {p w : ℝ}
variable [MeasurableSpace X]
variable (μ : Measure X) [IsProbabilityMeasure μ]

theorem select_center
    (h : (∫⁻ x, ∫⁻ y, input p w x y ∂μ ∂μ) ≤
      ∫⁻ z, ∫⁻ x, ∫⁻ y, output p w z x y ∂μ ∂μ ∂μ)
    (ht : (∫⁻ x, ∫⁻ y, input p w x y ∂μ ∂μ) ≠ ∞) :
    ∃ z : X, (∫⁻ x, ∫⁻ y, input p w x y ∂μ ∂μ) ≤
      ∫⁻ x, ∫⁻ y, output p w z x y ∂μ ∂μ := by
  let a := ∫⁻ x, ∫⁻ y, input p w x y ∂μ ∂μ
  let f (z : X) := ∫⁻ x, ∫⁻ y, output p w z x y ∂μ ∂μ
  change a ≤ (∫⁻ z, f z ∂μ) at h
  change a ≠ ∞ at ht
  change ∃ z, a ≤ f z
  by_contra! hn
  have hconst : (∫⁻ _ : X, a ∂μ) = a := by simp
  have hbound : (∫⁻ z, f z ∂μ) ≤ a := by
    calc
      (∫⁻ z, f z ∂μ) ≤ (∫⁻ _ : X, a ∂μ) := lintegral_mono fun z => (hn z).le
      _ = a := hconst
  have hf : (∫⁻ z, f z ∂μ) ≠ ∞ := (lt_of_le_of_lt hbound (lt_top_iff_ne_top.mpr ht)).ne
  have hlt : (∫⁻ z, f z ∂μ) < (∫⁻ _ : X, a ∂μ) :=
    lintegral_strict_mono (IsProbabilityMeasure.ne_zero μ) measurable_const.aemeasurable hf
      (Filter.Eventually.of_forall hn)
  rw [hconst] at hlt
  exact (not_lt_of_ge h) hlt

end Snowflake
