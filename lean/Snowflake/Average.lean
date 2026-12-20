import Snowflake.Defs

/-! Cyclic averaging on the triple product of a probability space. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Snowflake

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {p w : ℝ}
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable (μ : Measure X) [IsProbabilityMeasure μ]

theorem average (h : ∀ z x y : X,
    3 * input p w x y ≤ output p w z x y + output p w x y z + output p w y z x) :
    (∫⁻ x, ∫⁻ y, input p w x y ∂μ ∂μ) ≤
      ∫⁻ z, ∫⁻ x, ∫⁻ y, output p w z x y ∂μ ∂μ ∂μ := by
  let ν := μ.prod (μ.prod μ)
  let a : X × X → ℝ≥0∞ := fun q => input p w q.1 q.2
  let b : X × X × X → ℝ≥0∞ := fun t => output p w t.1 t.2.1 t.2.2
  have ha : Measurable a := by
    unfold a input
    fun_prop
  have hb : Measurable b := by
    unfold b output radial
    fun_prop
  -- The last two coordinates have law μ × μ.
  have hs : MeasurePreserving Prod.snd ν (μ.prod μ) := measurePreserving_snd
  have hxy : (∫⁻ t, a t.2 ∂ν) = ∫⁻ x, ∫⁻ y, input p w x y ∂μ ∂μ :=
    (hs.lintegral_comp ha).trans (lintegral_prod a ha.aemeasurable)
  have hzxy : (∫⁻ t, b t ∂ν) =
      ∫⁻ z, ∫⁻ x, ∫⁻ y, output p w z x y ∂μ ∂μ ∂μ := by
    refine (lintegral_prod (μ := μ) (ν := μ.prod μ) b hb.aemeasurable).trans ?_
    refine lintegral_congr fun z => ?_
    exact lintegral_prod (fun q : X × X => b (z, q))
      (hb.comp measurable_prodMk_left).aemeasurable
  -- Swap the blocks and reassociate to rotate the three coordinates.
  let τ : X × X × X → X × X × X := fun t => (t.2.1, t.2.2, t.1)
  have hτ : MeasurePreserving τ ν ν :=
    (measurePreserving_prodAssoc μ μ μ).comp Measure.measurePreserving_swap
  have hbτ : Measurable (fun t => b (τ t)) := hb.comp hτ.measurable
  have h₁ : (∫⁻ t, b (τ t) ∂ν) = ∫⁻ t, b t ∂ν := hτ.lintegral_comp hb
  have h₂ : (∫⁻ t, b (τ (τ t)) ∂ν) = ∫⁻ t, b (τ t) ∂ν := hτ.lintegral_comp hbτ
  apply (ENNReal.mul_le_mul_iff_right (a := 3) three_ne_zero ENNReal.ofNat_ne_top).mp
  rw [← hxy, ← hzxy, ← lintegral_const_mul' 3 _ ENNReal.ofNat_ne_top]
  calc
    _ ≤ ∫⁻ t, b t + b (τ t) + b (τ (τ t)) ∂ν :=
      lintegral_mono fun t => h t.1 t.2.1 t.2.2
    _ = _ := by
      have hsum : Measurable (fun t => b t + b (τ t)) := hb.add hbτ
      rw [lintegral_add_left hsum (fun t => b (τ (τ t))),
        lintegral_add_left hb (fun t => b (τ t)), h₂, h₁]
      ring

end Snowflake
