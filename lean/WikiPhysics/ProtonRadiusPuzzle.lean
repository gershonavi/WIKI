import WikiPhysics.Basic

/-!
# Proton radius puzzle — חידת רדיוס הפרוטון

**Experimental axioms (all with published 1σ bars).**
* `E_mu`: muonic-hydrogen 2S–2P splitting 202.3706 ± 0.0023 meV (Antognini et al. 2013);
* `r2010`: CODATA 2010 radius 0.8775 ± 0.0051 fm; `r2022`: CODATA 2022 radius 0.84075 ± 0.00064 fm;
* `r_toronto`: 0.833 ± 0.010 fm (Bezginov et al. 2019); `r_beyer`: 0.8335 ± 0.0095 fm (2017);
* `Ry2010`, `Ry2022`: Rydberg constant 10973731.568539 ± 0.000055 and 10973731.568157 ± 0.000012 m⁻¹
  (written as offsets from 10973731.568 m⁻¹).

**Results.**
* `muonic_radius`: every r ≥ 0 with `206.0668 − 5.2275 r² = E_mu` lies in (0.8405, 0.8413) fm (experimental error
  only; the theory coefficients are taken at their central values);
* `muonic_within_error_bar`: that radius lies in the CODATA 2022, Toronto and 2S–4P bars;
* `old_radius_outside_error_bar`: the CODATA 2010 radius gives a splitting more than 0.27 meV below the measurement;
* `rydberg_shift_within_error_bar`: fixing the 1S–2S frequency, the change of radius predicts a change of R∞ that
  agrees with the actual change between CODATA 2010 and 2022, within the propagated bars.

The finite-size coefficient of ordinary hydrogen (195.5 kHz/fm² for 2S) is computed from the leading formula with
rounded constants (`electronic_coefficient`). **Not checked:** the QED calculation and the scattering analyses.
-/

namespace WikiPhysics.ProtonRadiusPuzzle

noncomputable section

axiom E_mu : ℝ
axiom E_mu_bar : (pm 202.3706 0.0023).mem E_mu
axiom r2010 : ℝ
axiom r2010_bar : (pm 0.8775 0.0051).mem r2010
axiom r2022 : ℝ
axiom r2022_bar : (pm 0.84075 0.00064).mem r2022
axiom r_toronto : ℝ
axiom r_toronto_bar : (pm 0.833 0.010).mem r_toronto
axiom r_beyer : ℝ
axiom r_beyer_bar : (pm 0.8335 0.0095).mem r_beyer
/-- Rydberg constants minus 10973731.568 m⁻¹, in units of 10⁻⁶ m⁻¹. -/
axiom Ry2010 : ℝ
axiom Ry2010_bar : (pm 539 55).mem Ry2010
axiom Ry2022 : ℝ
axiom Ry2022_bar : (pm 157 12).mem Ry2022

theorem muonic_radius (r : ℝ) (h0 : 0 ≤ r) (h : 206.0336 + 0.0332 - 5.2275 * r ^ 2 = E_mu) :
    0.8405 < r ∧ r < 0.8413 := by
  obtain ⟨a, b⟩ := E_mu_bar
  have a' : (202.3683 : ℝ) ≤ E_mu := by linarith
  have b' : E_mu ≤ (202.3729 : ℝ) := by linarith
  constructor
  · by_contra hc
    push_neg at hc
    have : r ^ 2 ≤ 0.8405 ^ 2 := pow_le_pow_left₀ h0 hc 2
    norm_num at this
    linarith
  · by_contra hc
    push_neg at hc
    have : (0.8413 : ℝ) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by norm_num) hc 2
    norm_num at this
    linarith

/-- The muonic radius is inside three later published bars. -/
theorem muonic_within_error_bar (r : ℝ) (h0 : 0 ≤ r)
    (h : 206.0336 + 0.0332 - 5.2275 * r ^ 2 = E_mu) :
    |r - r2022| < 0.0013 ∧ (0.833 - 0.010 < r ∧ r < 0.833 + 0.010) ∧
    (0.8335 - 0.0095 < r ∧ r < 0.8335 + 0.0095) := by
  obtain ⟨a, b⟩ := muonic_radius r h0 h
  obtain ⟨c, d⟩ := r2022_bar
  refine ⟨?_, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rw [abs_lt]
  constructor <;> linarith

theorem old_radius_outside_error_bar :
    206.0336 + 0.0332 - 5.2275 * r2010 ^ 2 < E_mu - 0.27 := by
  obtain ⟨a, b⟩ := E_mu_bar
  obtain ⟨c, d⟩ := r2010_bar
  have a' : (202.3683 : ℝ) ≤ E_mu := by linarith
  have c' : (0.8724 : ℝ) ≤ r2010 := by linarith
  have : (0.8724 : ℝ) ^ 2 ≤ r2010 ^ 2 := pow_le_pow_left₀ (by norm_num) c' 2
  norm_num at this
  linarith

/-- Predicted change of R∞ (10⁻⁶ m⁻¹): (7/6)·C·Δ(r²)/(cR∞)·R∞ = (7/6)·C·Δ(r²)/c, with C = 8·195.5 kHz/fm². -/
def dRy : ℝ := 7 / 6 * (8 * 195.5e3) * (r2022 ^ 2 - r2010 ^ 2) / 299792458 * 1e6

theorem rydberg_shift_within_error_bar :
    -450 < dRy ∧ dRy < -320 ∧ |dRy - (Ry2022 - Ry2010)| < 70 + 67 := by
  obtain ⟨c, d⟩ := r2010_bar
  obtain ⟨e, f⟩ := r2022_bar
  obtain ⟨g, h⟩ := Ry2010_bar
  obtain ⟨i, j⟩ := Ry2022_bar
  have c' : (0.8724 : ℝ) ≤ r2010 := by linarith
  have d' : r2010 ≤ (0.8826 : ℝ) := by linarith
  have e' : (0.84011 : ℝ) ≤ r2022 := by linarith
  have f' : r2022 ≤ (0.84139 : ℝ) := by linarith
  have s1 : (0.8724 : ℝ) ^ 2 ≤ r2010 ^ 2 := pow_le_pow_left₀ (by norm_num) c' 2
  have s2 : r2010 ^ 2 ≤ (0.8826 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) d' 2
  have s3 : (0.84011 : ℝ) ^ 2 ≤ r2022 ^ 2 := pow_le_pow_left₀ (by norm_num) e' 2
  have s4 : r2022 ^ 2 ≤ (0.84139 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) f' 2
  norm_num at s1 s2 s3 s4 g h i j
  have lo : -450 < dRy := by
    unfold dRy
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by norm_num)]
    linarith
  have up : dRy < -320 := by
    unfold dRy
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by norm_num)]
    linarith
  refine ⟨lo, up, ?_⟩
  rw [abs_lt]
  constructor <;> linarith

/-! ## Worked numbers -/

/-- 2S coefficient of ordinary hydrogen in eV/fm² and kHz/fm². -/
theorem electronic_coefficient :
    8.08e-10 < 1 / 12 * (1 / 137.035999 : ℝ) ^ 4 * 0.5107208 ^ 3 / 197.3269804 ^ 2 * 1e6 ∧
    1 / 12 * (1 / 137.035999 : ℝ) ^ 4 * 0.5107208 ^ 3 / 197.3269804 ^ 2 * 1e6 < 8.09e-10 ∧
    195.4 < 8.0846e-10 / 4.135667696e-15 / (1000 : ℝ) ∧ 8.0846e-10 / 4.135667696e-15 / (1000 : ℝ) < 195.6 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem mass_ratio_cubed : 6.4e6 < (94.964 / 0.5107208 : ℝ) ^ 3 ∧ (94.964 / 0.5107208 : ℝ) ^ 3 < 6.5e6 := by
  constructor <;> norm_num

theorem wavelength : 6.12 < (1.23984198 : ℝ) / 0.2023706 ∧ (1.23984198 : ℝ) / 0.2023706 < 6.13 := by
  constructor <;> norm_num

theorem scattering_example :
    0.0302 < 0.01 * (0.841 / 0.1973270) ^ 2 / (6 : ℝ) ∧ 0.01 * (0.841 / 0.1973270) ^ 2 / (6 : ℝ) < 0.0304 ∧
    0.0329 < 0.01 * (0.8775 / 0.1973270) ^ 2 / (6 : ℝ) ∧ 0.01 * (0.8775 / 0.1973270) ^ 2 / (6 : ℝ) < 0.0331 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Two-transition algebra: with `¾R − ⅞C r²` fixed, `ΔR = (7/6) C Δ(r²)`. -/
theorem rydberg_correlation (R1 R2 C q1 q2 : ℝ)
    (h : 3 / 4 * R1 - 7 / 8 * C * q1 = 3 / 4 * R2 - 7 / 8 * C * q2) : R2 - R1 = 7 / 6 * C * (q2 - q1) := by
  linarith

end

end WikiPhysics.ProtonRadiusPuzzle
