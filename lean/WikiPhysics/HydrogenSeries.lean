import WikiPhysics.Basic

/-!
# Hydrogen spectral series

Checks for the Hebrew article "הסדרות הספקטרליות של המימן" (wavelengths in nm, `R_H` in m⁻¹):

* the hydrogen Rydberg constant `R_H = R_∞/(1 + mₑ/m_p)` lies in (10967758.3, 10967758.4);
* series limits `n'²/R_H`: Lyman 91.176 nm (not 91.175), Balmer 364.705, Paschen 820.587, Brackett 1458.82;
* first lines `1/(R_H(1/n'² − 1/(n'+1)²))`: Lyman-α 121.568, H-α 656.470 (vacuum; 656.288 in air),
  Paschen-α 1875.63, Humphreys-α 12371.9 (not 12370);
* overlap: the Brackett limit (1458.8 nm) is shorter than Paschen-α (1875.6 nm), so the series overlap,
  whereas the Lyman and Balmer series do not (`3/(4R) < 4/R`... the Lyman series ends at 121.57 < 364.7);
* the Bohr value of Lyman-α lies within 0.002 nm of the measured 121.5668 nm (an axiom; the window covers
  fine structure and the Lamb shift).
-/

namespace WikiPhysics.HydrogenSeries

open WikiPhysics

noncomputable def RH : ℝ := 10973731.568157 / (1 + 1 / 1836.15267343)

theorem RH_bounds : (10967758.3 : ℝ) < RH ∧ RH < 10967758.4 := by
  unfold RH; constructor <;> norm_num

theorem limit_formula (R n : ℝ) (hR : R ≠ 0) (hn : n ≠ 0) : 1 / (R * (1 / n ^ 2)) = n ^ 2 / R := by
  field_simp

theorem lyman_limit : (91.176 : ℝ) < 1e9 / RH ∧ 1e9 / RH < 91.177 := by
  obtain ⟨h1, h2⟩ := RH_bounds
  have hp : 0 < RH := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem series_limits : (364.70 : ℝ) < 4e9 / RH ∧ 4e9 / RH < 364.71 ∧ (820.58 : ℝ) < 9e9 / RH ∧ 9e9 / RH < 820.59 ∧
    (1458.82 : ℝ) < 16e9 / RH ∧ 16e9 / RH < 1458.83 := by
  obtain ⟨h1, h2⟩ := RH_bounds
  have hp : 0 < RH := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (rw [lt_div_iff₀ hp]; nlinarith)
    | (rw [div_lt_iff₀ hp]; nlinarith)

theorem lyman_alpha : (121.5684 : ℝ) < 1e9 / (RH * (1 - 1 / 4)) ∧ 1e9 / (RH * (1 - 1 / 4)) < 121.5685 := by
  obtain ⟨h1, h2⟩ := RH_bounds
  have hp : 0 < RH * (1 - 1 / 4) := by nlinarith
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem h_alpha : (656.469 : ℝ) < 1e9 / (RH * (1 / 4 - 1 / 9)) ∧ 1e9 / (RH * (1 / 4 - 1 / 9)) < 656.471 := by
  obtain ⟨h1, h2⟩ := RH_bounds
  have hp : 0 < RH * (1 / 4 - 1 / 9) := by nlinarith
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem h_alpha_air : (656.28 : ℝ) < 656.469 / 1.000277 ∧ 656.471 / (1.000277 : ℝ) < 656.30 := by norm_num

theorem humphreys_alpha : (12371 : ℝ) < 1e9 / (RH * (1 / 36 - 1 / 49)) ∧ 1e9 / (RH * (1 / 36 - 1 / 49)) < 12373 := by
  obtain ⟨h1, h2⟩ := RH_bounds
  have hp : 0 < RH * (1 / 36 - 1 / 49) := by nlinarith
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-- Paschen-α is longer than the Brackett limit: `1/(R(1/9 − 1/16)) > 16/R`. -/
theorem paschen_brackett_overlap (R : ℝ) (hR : 0 < R) : 16 / R < 1 / (R * (1 / 9 - 1 / 16)) := by
  rw [div_lt_div_iff₀ hR (by positivity)]; nlinarith

/-- Lyman-α is shorter than the Balmer limit: `1/(R·3/4) < 4/R`. -/
theorem lyman_balmer_separate (R : ℝ) (hR : 0 < R) : 1 / (R * (1 - 1 / 4)) < 4 / R := by
  rw [div_lt_div_iff₀ (by positivity) hR]; nlinarith

/-- Measured Lyman-α wavelength (vacuum, nm), 0.002 nm comparison window. -/
axiom lya_meas : ℝ
axiom lya_meas_bar : (pm 121.5668 0.002).mem lya_meas

theorem lyman_alpha_within_error_bar : (pm 121.5668 0.002).mem (1e9 / (RH * (1 - 1 / 4))) := by
  obtain ⟨h1, h2⟩ := lyman_alpha
  simp only [pm, Bar.mem]
  constructor <;> linarith

end WikiPhysics.HydrogenSeries
