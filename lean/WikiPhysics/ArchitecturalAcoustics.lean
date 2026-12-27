import WikiPhysics.Basic

/-!
# Architectural acoustics (אקוסטיקה אדריכלית)

Checks of the derivations and worked examples of the article.

* **Diffuse-field wall flux**: `∫₀^{π/2} cos θ sin θ dθ = 1/2`, so `(wc/4π) · 2π · 1/2 = wc/4`.
* **Decay**: `w₀ e^{−t/τ}` solves `V w' = −(A c / 4) w` with `τ = 4V/(cA)` (`HasDerivAt`).
* **Sabine's constant**: `24 ln 10 / 343 ∈ (0.1610, 0.1612)`, with `ln 10` bounded through
  `3 ln 10 = 10 ln 2 − ln 1.024` and `1 − 1/x ≤ ln x ≤ x − 1`.
* **Classroom**: total absorption 69.4 and 17.4 m² sabin, `T60 ≈ 0.557 s` and `≈ 2.22 s`;
  mean free path `4V/S ≈ 3.58 m`, mean absorption coefficient `69.4/268`.
* **Critical distance** `√(69.4/(16π)) ∈ (1.17, 1.18) m`.
* **Room modes** of a 5 × 4 × 3 m room: 34.3, 42.875, 57.1…, and the (1,1,0) mode `≈ 54.9 Hz`;
  Schroeder frequency `2000 √(0.5/60) ∈ (182, 183.5) Hz`.
* **Mass law**: doubling mass or frequency adds `20 log₁₀ 2 ∈ (6.0, 6.03) dB`; the 100 kg/m² wall at
  500 Hz: `20 log₁₀(50000) − 47 ∈ (46.9, 47.1) dB`.
* **Leak**: the area-averaged transmission coefficient with a 0.1 % gap is `1.00999e-3`, so the wall
  insulates about 30 dB instead of 50.
* **NRC** example `(0.30 + 0.55 + 0.80 + 0.90)/4 = 0.6375`.

**No experimental axiom**: the numbers in the article are design examples (typical absorption
coefficients, an assumed room), not measurements of a specific object; the speed of sound 343 m/s is
an input (its measured value is checked in `VelocityPotential.lean`).
-/

namespace WikiPhysics.ArchitecturalAcoustics

open Real

noncomputable section

/-! ## ln 10 -/

theorem log_ten_bounds : 2.3024 < Real.log 10 ∧ Real.log 10 < 2.3027 := by
  have e : (1.024 : ℝ) = 2 ^ 10 / 10 ^ 3 := by norm_num
  have hd : Real.log 1.024 = 10 * Real.log 2 - 3 * Real.log 10 := by
    rw [e, Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; push_cast; ring
  have hu := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1.024 by norm_num)
  have hl := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1.024 by norm_num)
  rw [show (1 : ℝ) - 1.024⁻¹ = 0.0234375 by norm_num] at hl
  rw [show (1.024 : ℝ) - 1 = 0.024 by norm_num] at hu
  have l2 := Real.log_two_gt_d9; have u2 := Real.log_two_lt_d9
  constructor <;> linarith

/-! ## Diffuse field and decay -/

theorem hemisphere_integral : ∫ θ in (0:ℝ)..(π / 2), Real.cos θ * Real.sin θ = 1 / 2 := by
  have hd : ∀ x ∈ Set.uIcc (0:ℝ) (π / 2),
      HasDerivAt (fun t => Real.sin t ^ 2 / 2) (Real.cos x * Real.sin x) x := by
    intro x _
    have := ((Real.hasDerivAt_sin x).pow 2).div_const 2
    convert this using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp

theorem wall_flux (w c0 : ℝ) : w * c0 / (4 * π) * (2 * π) * (1 / 2) = w * c0 / 4 := by
  have := Real.pi_pos.ne'
  first | (field_simp; ring) | field_simp

/-- `w(t) = w₀ e^{−t/τ}` with `τ = 4V/(cA)` solves `V w' = −(A c/4) w` -/
theorem decay (w0 V A c0 t : ℝ) (hV : V ≠ 0) (hA : A ≠ 0) (hc : c0 ≠ 0) :
    HasDerivAt (fun s => w0 * Real.exp (-s / (4 * V / (c0 * A))))
      (-(A * c0 / 4) / V * (w0 * Real.exp (-t / (4 * V / (c0 * A))))) t := by
  have h1 : HasDerivAt (fun s => -s / (4 * V / (c0 * A))) (-1 / (4 * V / (c0 * A))) t := by
    exact (hasDerivAt_neg t).div_const (4 * V / (c0 * A))
  have h2 := (h1.exp).const_mul w0
  convert h2 using 1 <;> first | rfl | (field_simp; ring) | field_simp | ring

/-! ## Sabine's constant -/

def sabineK : ℝ := 24 * Real.log 10 / 343

theorem sabineK_bounds : 0.1610 < sabineK ∧ sabineK < 0.1612 := by
  obtain ⟨l, u⟩ := log_ten_bounds
  unfold sabineK; constructor <;> linarith

/-! ## Classroom -/

theorem absorption_with : (80 : ℝ) * 0.10 + 80 * 0.70 + 108 * 0.05 = 69.4 := by norm_num
theorem absorption_without : (80 : ℝ) * 0.10 + 80 * 0.05 + 108 * 0.05 = 17.4 := by norm_num
theorem surface : (80 : ℝ) + 80 + 2 * (10 + 8) * 3 = 268 := by norm_num

theorem T60_with : 0.556 < (0.161 : ℝ) * 240 / 69.4 ∧ (0.161 : ℝ) * 240 / 69.4 < 0.558 := by
  constructor <;> norm_num
theorem T60_without : 2.22 < (0.161 : ℝ) * 240 / 17.4 ∧ (0.161 : ℝ) * 240 / 17.4 < 2.23 := by
  constructor <;> norm_num
theorem mean_free_path : 3.58 < (4 : ℝ) * 240 / 268 ∧ (4 : ℝ) * 240 / 268 < 3.59 := by
  constructor <;> norm_num
theorem mean_alpha : 0.258 < (69.4 : ℝ) / 268 ∧ (69.4 : ℝ) / 268 < 0.26 := by
  constructor <;> norm_num

theorem critical_distance : 1.17 < Real.sqrt (69.4 / (16 * π)) ∧ Real.sqrt (69.4 / (16 * π)) < 1.18 := by
  have hp1 := Real.pi_gt_d4; have hp2 := Real.pi_lt_d4
  have a1 : (1.17 : ℝ) ^ 2 < 69.4 / (16 * π) := by rw [lt_div_iff₀ (by positivity)]; nlinarith
  have a2 : 69.4 / (16 * π) < (1.18 : ℝ) ^ 2 := by rw [div_lt_iff₀ (by positivity)]; nlinarith
  have l := Real.sqrt_lt_sqrt (by positivity) a1
  have u := Real.sqrt_lt_sqrt (by positivity) a2
  rw [Real.sqrt_sq (by norm_num)] at l u
  exact ⟨l, u⟩

/-! ## Room modes -/

theorem mode_100 : (343 : ℝ) / 2 * (1 / 5) = 34.3 := by norm_num
theorem mode_010 : (343 : ℝ) / 2 * (1 / 4) = 42.875 := by norm_num

theorem mode_110 : 54.8 < 343 / 2 * Real.sqrt (1 / 25 + 1 / 16) ∧ 343 / 2 * Real.sqrt (1 / 25 + 1 / 16) < 55 := by
  have l := Real.sqrt_lt_sqrt (by positivity) (show (0.3197 : ℝ) ^ 2 < 1 / 25 + 1 / 16 by norm_num)
  have u := Real.sqrt_lt_sqrt (by positivity) (show (1 / 25 + 1 / 16 : ℝ) < 0.3206 ^ 2 by norm_num)
  rw [Real.sqrt_sq (by norm_num)] at l u
  constructor <;> linarith

theorem schroeder : 182 < 2000 * Real.sqrt (0.5 / 60) ∧ 2000 * Real.sqrt (0.5 / 60) < 183.5 := by
  have l := Real.sqrt_lt_sqrt (by positivity) (show (0.091 : ℝ) ^ 2 < 0.5 / 60 by norm_num)
  have u := Real.sqrt_lt_sqrt (by positivity) (show (0.5 / 60 : ℝ) < 0.09175 ^ 2 by norm_num)
  rw [Real.sqrt_sq (by norm_num)] at l u
  constructor <;> linarith

/-! ## Mass law -/

/-- `20 log₁₀ 2 = 20 ln 2 / ln 10` -/
theorem doubling : 6.0 < 20 * (Real.log 2 / Real.log 10) ∧ 20 * (Real.log 2 / Real.log 10) < 6.03 := by
  obtain ⟨l, u⟩ := log_ten_bounds
  have l2 := Real.log_two_gt_d9; have u2 := Real.log_two_lt_d9
  have q1 : 0.3 < Real.log 2 / Real.log 10 := by rw [lt_div_iff₀ (by linarith)]; nlinarith
  have q2 : Real.log 2 / Real.log 10 < 0.3015 := by rw [div_lt_iff₀ (by linarith)]; nlinarith
  constructor <;> linarith

/-- the 100 kg/m² wall at 500 Hz: `20 log₁₀(50000) − 47 = 20 (5 − log₁₀ 2) − 47` -/
theorem wall_500 : 46.9 < 20 * (5 - Real.log 2 / Real.log 10) - 47 ∧
    20 * (5 - Real.log 2 / Real.log 10) - 47 < 47.1 := by
  obtain ⟨l, u⟩ := log_ten_bounds
  have l2 := Real.log_two_gt_d9; have u2 := Real.log_two_lt_d9
  have q1 : 0.3009 < Real.log 2 / Real.log 10 := by rw [lt_div_iff₀ (by linarith)]; nlinarith
  have q2 : Real.log 2 / Real.log 10 < 0.3011 := by rw [div_lt_iff₀ (by linarith)]; nlinarith
  constructor <;> linarith

theorem log10_50000 : (50000 : ℝ) = 10 ^ 5 / 2 := by norm_num

/-! ## The gap -/

theorem gap_tau : ((10 - 0.01) * 1e-5 + 0.01 * 1) / 10 = (1.00999e-3 : ℝ) := by norm_num

theorem gap_about_30dB : (1e-3 : ℝ) < 1.00999e-3 ∧ (1.00999e-3 : ℝ) < 1.02e-3 := by
  constructor <;> norm_num

theorem nrc : ((0.30 : ℝ) + 0.55 + 0.80 + 0.90) / 4 = 0.6375 := by norm_num

end

end WikiPhysics.ArchitecturalAcoustics
