import Snowflake.Defs

/-! A uniform Hölder estimate for the centered radial power map. -/
noncomputable section
namespace Snowflake

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {w : ℝ}

private lemma radial_upper_ordered (hw : 0 < w) (hw1 : w < 1) (z x y : X)
    (hxy : ‖y - z‖ ≤ ‖x - z‖) :
    ‖radial w z x - radial w z y‖ ≤ 2 * ‖x - y‖ ^ w := by
  rcases le_or_gt ‖x - z‖ ‖x - y‖ with h | h
  · refine (norm_sub_le _ _).trans ?_
    rw [radial_norm hw, radial_norm hw, two_mul]
    exact add_le_add (Real.rpow_le_rpow (norm_nonneg _) h hw.le)
      (Real.rpow_le_rpow (norm_nonneg _) (hxy.trans h) hw.le)
  by_cases heq : x = y
  · subst y
    simp [Real.zero_rpow hw.ne']
  have hd : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
  have hr := hd.trans h
  have ht : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := norm_sub_le_norm_sub_add_norm_sub ..
  have hs : 0 < ‖y - z‖ := by linarith only [ht, h]
  -- Split the difference at the smaller vector scaled by the outer coefficient.
  let a := ‖x - z‖ ^ (w - 1)
  let b := ‖y - z‖ ^ (w - 1)
  have ha : 0 ≤ a := (Real.rpow_pos_of_pos hr _).le
  have hab : a ≤ b := Real.rpow_le_rpow_of_nonpos hs hxy (sub_nonpos.mpr hw1.le)
  have hstep : a * ‖x - y‖ ≤ ‖x - y‖ ^ w := by
    calc
      _ ≤ ‖x - y‖ ^ (w - 1) * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hd h.le (sub_nonpos.mpr hw1.le)) hd.le
      _ = _ := by rw [← Real.rpow_add_one hd.ne', sub_add_cancel]
  have hdiff : (b - a) * ‖y - z‖ ≤ a * ‖x - y‖ := by
    have hpow : b * ‖y - z‖ ≤ a * ‖x - z‖ := by
      dsimp only [a, b]
      rw [← Real.rpow_add_one hs.ne', ← Real.rpow_add_one hr.ne', sub_add_cancel]
      exact Real.rpow_le_rpow hs.le hxy hw.le
    rw [sub_mul, sub_le_iff_le_add, ← mul_add]
    exact hpow.trans (mul_le_mul_of_nonneg_left ht ha)
  calc
    _ ≤ ‖radial w z x - a • (y - z)‖ + ‖a • (y - z) - radial w z y‖ :=
      norm_sub_le_norm_sub_add_norm_sub ..
    _ = a * ‖x - y‖ + (b - a) * ‖y - z‖ := by
      change ‖a • (x - z) - a • (y - z)‖ + ‖a • (y - z) - b • (y - z)‖ = _
      rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ha, norm_sub_rev (a • (y - z)), ← sub_smul, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)]
    _ ≤ _ := by rw [two_mul]; exact add_le_add hstep (hdiff.trans hstep)

theorem radial_upper (hw : 0 < w) (hw1 : w < 1) (z x y : X) :
    ‖radial w z x - radial w z y‖ ≤ 2 * ‖x - y‖ ^ w := by
  rcases le_total ‖y - z‖ ‖x - z‖ with h | h
  · exact radial_upper_ordered hw hw1 z x y h
  · rw [norm_sub_rev, norm_sub_rev x y]
    exact radial_upper_ordered hw hw1 z y x h

end Snowflake
