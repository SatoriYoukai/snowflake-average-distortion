import Snowflake.Defs

namespace Snowflake

/-- If twice a nonnegative value is at most the sum of three others, Jensen's
inequality bounds its power by the mean of the three rescaled powers. -/
theorem mean_pow {p : ℝ} (hp : 1 ≤ p) {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : 2 * d ≤ a + b + c) :
    3 * d ^ p ≤ (3 / 2 * a) ^ p + (3 / 2 * b) ^ p + (3 / 2 * c) ^ p := by
  let u : ℝ := 3 / 2 * a
  let v : ℝ := 3 / 2 * b
  let w : ℝ := 3 / 2 * c
  let m : ℝ := (1 / 2) * u + (1 / 2) * v
  have hu : 0 ≤ u := by
    dsimp only [u]
    positivity
  have hv : 0 ≤ v := by
    dsimp only [v]
    positivity
  have hw : 0 ≤ w := by
    dsimp only [w]
    positivity
  have hm : 0 ≤ m := by
    dsimp only [m]
    positivity
  have two_point {x y s t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
      (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
      (s * x + t * y) ^ p ≤ s * x ^ p + t * y ^ p := by
    simpa only [smul_eq_mul] using
      (convexOn_rpow hp).2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy) hs ht hst
  have hmid : m ^ p ≤ (1 / 2) * u ^ p + (1 / 2) * v ^ p :=
    two_point (s := 1 / 2) (t := 1 / 2) hu hv (by norm_num) (by norm_num) (by norm_num)
  have hmean : ((2 / 3) * m + (1 / 3) * w) ^ p ≤ (2 / 3) * m ^ p + (1 / 3) * w ^ p :=
    two_point (s := 2 / 3) (t := 1 / 3) hm hw (by norm_num) (by norm_num) (by norm_num)
  have hbound : d ≤ (2 / 3) * m + (1 / 3) * w := by
    dsimp only [m, u, v, w]
    linarith only [h]
  have hpow := Real.rpow_le_rpow hd hbound (le_trans zero_le_one hp)
  change 3 * d ^ p ≤ u ^ p + v ^ p + w ^ p
  linarith only [hmid, hmean, hpow]

end Snowflake
