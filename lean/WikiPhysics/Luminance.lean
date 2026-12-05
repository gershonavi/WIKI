import WikiPhysics.Basic

/-!
# Luminance (לומיננס)

* Lambertian surface: ∫ L cos θ dΩ over the hemisphere = π L, since
  ∫₀^{π/2} cos θ sin θ dθ = 1/2.
* Paper with R = 0.8 under 500 lx: L = E R / π ≈ 127 cd/m².
* Conservation of luminance limits solar concentration to 1/sin² θ☉ ≈ 46 200 (in air).
* Unit conversions (stilb, apostilb, lambert, foot-lambert) and the astronomers'
  magnitudes per square arcsecond.
-/

namespace WikiPhysics.Luminance

open Real intervalIntegral

/-- The hemisphere integral of cos θ (times sin θ from dΩ = sin θ dθ dφ). -/
theorem cos_sin_integral : ∫ θ in (0 : ℝ)..(π / 2), cos θ * sin θ = 1 / 2 := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) (π / 2),
      HasDerivAt (fun θ => sin θ ^ 2 / 2) (cos θ * sin θ) x := by
    intro x _
    have := ((hasDerivAt_sin x).pow 2).div_const 2
    convert this using 1
    first | ring1 | (norm_num; ring1) | (simp; ring1) | simp | norm_num
  rw [integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
  simp

/-- Exitance of a Lambertian surface: M = 2π · L · ½ = π L. -/
theorem lambert_exitance (L : ℝ) : 2 * π * (L * (1 / 2)) = π * L := by ring

/-- Diffuse reflector: L = E R / π. White paper, R = 0.8, under 500 lx. -/
noncomputable def paperL : ℝ := 500 * 0.8 / π

theorem paper_luminance : 126 < paperL ∧ paperL < 128 := by
  unfold paperL
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  constructor
  · rw [lt_div_iff₀ (by linarith)]; nlinarith
  · rw [div_lt_iff₀ (by linarith)]; nlinarith

/-- Half-angle of the Sun, 0.2666° = 0.004653 rad. Maximum concentration in air,
1/sin² θ, lies between 46 000 and 46 200. -/
theorem max_concentration :
    46000 < 1 / sin (0.004653 : ℝ) ^ 2 ∧ 1 / sin (0.004653 : ℝ) ^ 2 < 46200 := by
  have hpos : (0 : ℝ) < 0.004653 := by norm_num
  have hs1 := Real.sin_lt hpos
  have hs2 := Real.sin_gt_sub_cube hpos (by norm_num)
  have hspos : 0 < sin (0.004653 : ℝ) := by linarith [show (0:ℝ) < 0.004653 - 0.004653 ^ 3 / 4 by norm_num]
  have hsq : 0 < sin (0.004653 : ℝ) ^ 2 := by positivity
  have hup : sin (0.004653 : ℝ) ^ 2 < (0.004653 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hs1 hspos.le (by norm_num)
  have hdn : (0.004653 - 0.004653 ^ 3 / 4 : ℝ) ^ 2 < sin (0.004653 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hs2 (by norm_num) (by norm_num)
  constructor
  · rw [lt_div_iff₀ hsq]; nlinarith
  · rw [div_lt_iff₀ hsq]; nlinarith

/-- In glass (n = 1.5) the limit is n² times larger. -/
theorem concentration_in_glass : (1.5 : ℝ) ^ 2 * 46000 = 103500 := by norm_num

/-! ## Units -/

/-- 1 stilb = 1 cd/cm² = 10⁴ cd/m². -/
theorem stilb : (1 : ℝ) / (0.01 ^ 2) = 10000 := by norm_num

/-- 1 foot-lambert = (1/π) cd/ft², with 1 ft = 0.3048 m: about 3.426 cd/m². -/
noncomputable def footLambert : ℝ := 1 / π / 0.3048 ^ 2

theorem footLambert_value : 3.42 < footLambert ∧ footLambert < 3.43 := by
  unfold footLambert
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor
  · rw [div_div, lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_div, div_lt_iff₀ (by positivity)]; nlinarith

/-- Surface brightness: 22 mag/arcsec² ↔ 10.8×10⁴ · 10^(−0.4·22) cd/m² ≈ 1.7×10⁻⁴. -/
theorem dark_sky : (10.8e4 : ℝ) * (10 : ℝ) ^ (-(8.8 : ℝ)) < 1.8e-4 ∧
    1.6e-4 < (10.8e4 : ℝ) * (10 : ℝ) ^ (-(8.8 : ℝ)) := by
  have hdec : (10 : ℝ) ^ (-(8.8 : ℝ)) = (10 : ℝ) ^ (-(9 : ℝ)) * (10 : ℝ) ^ ((0.2 : ℝ)) := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  have hlo : (1 : ℝ) < (10 : ℝ) ^ ((0.2 : ℝ)) := Real.one_lt_rpow (by norm_num) (by norm_num)
  -- 10^0.2 < 1.6 because 1.6^5 = 10.48576 > 10
  have hhi : (10 : ℝ) ^ ((0.2 : ℝ)) < 1.6 := by
    have h5 : ((10 : ℝ) ^ ((0.2 : ℝ))) ^ (5 : ℕ) = 10 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    by_contra hc
    push_neg at hc
    have : (1.6 : ℝ) ^ 5 ≤ ((10 : ℝ) ^ ((0.2 : ℝ))) ^ 5 := pow_le_pow_left₀ (by norm_num) hc 5
    rw [h5] at this; norm_num at this
  have hlo2 : (1.5 : ℝ) < (10 : ℝ) ^ ((0.2 : ℝ)) := by
    have h5 : ((10 : ℝ) ^ ((0.2 : ℝ))) ^ (5 : ℕ) = 10 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    by_contra hc
    push_neg at hc
    have : ((10 : ℝ) ^ ((0.2 : ℝ))) ^ 5 ≤ (1.5 : ℝ) ^ 5 :=
      pow_le_pow_left₀ (by positivity) hc 5
    rw [h5] at this; norm_num at this
  have h9 : (10 : ℝ) ^ (-(9 : ℝ)) = 1e-9 := by
    rw [Real.rpow_neg (by norm_num)]; norm_num
  rw [hdec, h9]
  constructor <;> nlinarith

end WikiPhysics.Luminance
