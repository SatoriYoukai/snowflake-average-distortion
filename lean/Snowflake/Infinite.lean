import Snowflake.Defs

/-! Infinite input energy forces infinite output energy at every centre. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Snowflake

private lemma power_bound {q d a b : ℝ} (hq : 0 ≤ q) (hd : 0 ≤ d)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : d ≤ a + b) :
    ENNReal.ofReal (d ^ q) ≤ ENNReal.ofReal ((2 : ℝ) ^ q) *
      (ENNReal.ofReal (a ^ q) + ENNReal.ofReal (b ^ q)) := by
  rw [← ENNReal.ofReal_rpow_of_nonneg hd hq,
    ← ENNReal.ofReal_rpow_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hq,
    ← ENNReal.ofReal_rpow_of_nonneg ha hq, ← ENNReal.ofReal_rpow_of_nonneg hb hq,
    ENNReal.ofReal_ofNat]
  exact (ENNReal.rpow_le_rpow ((ENNReal.ofReal_le_ofReal h).trans ENNReal.ofReal_add_le)
    hq).trans (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hq)

private lemma integrate_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f g : α → ℝ≥0∞} {k c : ℝ≥0∞}
    (hk : k ≠ ∞) (h : ∀ y, f y ≤ k * (g y + c)) :
    (∫⁻ y, f y ∂μ) ≤ k * ((∫⁻ y, g y ∂μ) + c) := by
  calc
    _ ≤ ∫⁻ y, k * (g y + c) ∂μ := lintegral_mono h
    _ = _ := by
      rw [lintegral_const_mul' k _ hk, lintegral_add_right g measurable_const,
        lintegral_const, measure_univ, mul_one]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {p w : ℝ}
variable [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem infinite (hp : 1 ≤ p) (hw : 0 < w)
    (h : (∫⁻ x, ∫⁻ y, input p w x y ∂μ ∂μ) = ∞) (z : X) :
    (∫⁻ x, ∫⁻ y, output p w z x y ∂μ ∂μ) = ∞ := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  let K := ENNReal.ofReal ((2 : ℝ) ^ (p * w))
  have hK : K ≠ ∞ := ENNReal.ofReal_ne_top
  let M := ∫⁻ y, input p w y z ∂μ
  have hM : M = ∞ := by
    have aux (x : X) : (∫⁻ y, input p w x y ∂μ) ≤ K * (input p w x z + M) := by
      rw [add_comm (input p w x z)]
      refine integrate_bound μ (g := fun y => input p w y z) hK (fun y => ?_)
      exact power_bound (mul_nonneg hp0 hw.le) (norm_nonneg _) (norm_nonneg _)
        (norm_nonneg _) (by
          rw [add_comm, norm_sub_rev y z]
          simpa only [dist_eq_norm] using dist_triangle x z y)
    have bound : (∫⁻ x, ∫⁻ y, input p w x y ∂μ ∂μ) ≤ K * (M + M) :=
      integrate_bound μ (g := fun x => input p w x z) hK aux
    rw [h] at bound
    by_contra hfin
    exact ENNReal.mul_ne_top hK (ENNReal.add_ne_top.mpr ⟨hfin, hfin⟩) (top_unique bound)
  have row (x : X) : (∫⁻ y, output p w z x y ∂μ) = ∞ := by
    have bound : M ≤ ENNReal.ofReal ((2 : ℝ) ^ p) *
        ((∫⁻ y, output p w z x y ∂μ) + ENNReal.ofReal (‖radial w z x‖ ^ p)) := by
      refine integrate_bound μ (f := fun y => input p w y z) (g := output p w z x)
        ENNReal.ofReal_ne_top (fun y => ?_)
      rw [input, mul_comm p w, Real.rpow_mul (norm_nonneg _), ← radial_norm hw]
      unfold output
      apply power_bound hp0 (norm_nonneg _) (by positivity) (norm_nonneg _)
      calc
        _ ≤ ‖radial w z x - radial w z y‖ + ‖radial w z x‖ := by
          simpa only [dist_eq_norm, sub_zero, norm_sub_rev (radial w z y) (radial w z x)]
            using dist_triangle (radial w z y) (radial w z x) 0
        _ ≤ _ := by linarith only [norm_nonneg (radial w z x - radial w z y)]
    rw [hM] at bound
    by_contra hfin
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.ofReal_ne_top⟩) (top_unique bound)
  simp_rw [row]
  rw [lintegral_const, measure_univ, mul_one]

end Snowflake
