import Snowflake.Jensen

/-! The three cyclic differences recover twice a single radial vector. -/
noncomputable section
open scoped ENNReal
namespace Snowflake

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {p w : ℝ}

private lemma radial_swap (w : ℝ) (z x : X) :
    radial w z x = -radial w x z := by
  unfold radial
  rw [← neg_sub z x, norm_neg, smul_neg]

theorem triple (hp : 1 ≤ p) (hw : 0 < w) (z x y : X) :
    3 * input p w x y ≤ output p w z x y + output p w x y z + output p w y z x := by
  let a := radial w z x - radial w z y
  let b := radial w x y - radial w x z
  let c := radial w y z - radial w y x
  have identity : (2 : ℝ) • radial w y x = a - b - c := by
    dsimp only [a, b, c]
    rw [two_smul, radial_swap w z x, radial_swap w x y, radial_swap w y z]
    abel
  have h : 2 * ‖x - y‖ ^ w ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
    calc
      _ = ‖(2 : ℝ) • radial w y x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          radial_norm hw]
      _ = ‖a - b - c‖ := by rw [identity]
      _ ≤ ‖a - b‖ + ‖c‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add (norm_sub_le _ _) le_rfl
  have hpow := ENNReal.ofReal_le_ofReal (mean_pow hp (norm_nonneg a) (norm_nonneg b)
    (norm_nonneg c) (Real.rpow_nonneg (norm_nonneg (x - y)) w) h)
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat] at hpow
  unfold input output
  rw [mul_comm p w, Real.rpow_mul (norm_nonneg _) w p]
  exact hpow.trans (ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le le_rfl))

end Snowflake
