import WikiPhysics.Basic

/-!
# Spinthariscope — worked numbers

* the ²⁴¹Am alpha line: E_α = (Q − E*) · M_Np/(M_Np + M_α) with Q = 5637.82 keV, E* = 59.5409 keV
  (non-relativistic sharing; the relativistic value is 0.07 keV lower), against the measured line;
  ignoring the nuclear recoil is excluded;
* Geiger's range rule R ≈ 0.318 E^{3/2} cm for E = 5.4856 MeV (with E^{3/2} bounds) ≈ 4.1 cm;
* solid angle: a point source at 1 mm from a screen of radius 5 mm sends (1 − 1/√26)/2 ≈ 40 %;
* photons per α in ZnS(Ag) at ~20 % efficiency and 2.76 eV per photon ≈ 4 × 10⁵;
* Rutherford & Geiger (1908): 9.3 × 10⁻¹⁰ esu per α ⇒ e ≈ 4.65 × 10⁻¹⁰ esu.
-/

namespace WikiPhysics.Spinthariscope

/-- Non-relativistic alpha energy in keV. -/
noncomputable def Ealpha : ℝ := (5637.82 - 59.5409) * 237.0481736 / (237.0481736 + 4.002603254)

theorem Ealpha_value : (5485.6 : ℝ) < Ealpha ∧ Ealpha < 5485.7 := by
  unfold Ealpha; constructor <;> norm_num

/-- Measured main alpha line of ²⁴¹Am: 5485.56 ± 0.12 keV. -/
axiom Ealpha_exp : ℝ
axiom Ealpha_measured : (pm 5485.56 0.12).mem Ealpha_exp

theorem two_body_within_error_bar : (pm 5485.56 0.12).mem Ealpha := by
  unfold Ealpha; constructor <;> norm_num

/-- Without recoil the α would carry the whole Q − E* = 5578.28 keV: excluded. -/
theorem no_recoil_excluded : ¬ (pm 5485.56 0.12).mem (5637.82 - 59.5409) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Recoil energy of the neptunium nucleus: (Q − E*) − E_α ∈ (92.5, 92.7) keV (non-relativistic). -/
theorem recoil : (92.5 : ℝ) < (5637.82 - 59.5409) - Ealpha ∧ (5637.82 - 59.5409) - Ealpha < 92.7 := by
  unfold Ealpha; constructor <;> norm_num

/-- Range: 0.318 × E^{3/2} with E^{3/2} ∈ (12.84, 12.86) gives (4.08, 4.09) cm. -/
theorem geiger_range (x : ℝ) (h1 : 12.84 < x) (h2 : x < 12.86) :
    (4.08 : ℝ) < 0.318 * x ∧ 0.318 * x < 4.09 := by
  constructor <;> linarith

/-- … where 5.4856^{3/2} = √(5.4856³) ∈ (12.84, 12.86). -/
theorem E_three_halves : (12.84 : ℝ) < Real.sqrt (5.4856 ^ 3) ∧ Real.sqrt (5.4856 ^ 3) < 12.86 := by
  constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

/-- Solid-angle fraction (1 − d/√(d²+r²))/2 for d = 1, r = 5 (mm), with √26 ∈ (5.099, 5.1): ∈ (0.401, 0.402). -/
theorem solid_angle (s : ℝ) (h1 : 5.099 < s) (h2 : s < 5.1) :
    (0.401 : ℝ) < (1 - 1 / s) / 2 ∧ (1 - 1 / s) / 2 < 0.402 := by
  have hs : 0 < s := by linarith
  have a1 : (0.19607 : ℝ) < 1 / s := by rw [lt_div_iff₀ hs]; nlinarith
  have a2 : 1 / s < (0.19612 : ℝ) := by rw [div_lt_iff₀ hs]; nlinarith
  constructor <;> linarith

/-- Photons per α: 0.20 × 5.4856 × 10⁶ eV / 2.76 eV ∈ (3.97, 3.98) × 10⁵. -/
theorem photons : (3.97e5 : ℝ) < 0.20 * 5.4856e6 / 2.76 ∧ (0.20 : ℝ) * 5.4856e6 / 2.76 < 3.98e5 := by
  constructor <;> norm_num

/-- Rutherford–Geiger: charge per α 9.3 × 10⁻¹⁰ esu, so e = 4.65 × 10⁻¹⁰ esu; modern e in esu
(e[C] × c × 10) ≈ 4.803 × 10⁻¹⁰, about 3 % higher. -/
theorem rg_charge : (9.3e-10 : ℝ) / 2 = 4.65e-10 ∧
    (4.803e-10 : ℝ) < e * c * 10 ∧ e * c * 10 < 4.804e-10 := by
  unfold e c; refine ⟨by norm_num, by norm_num, by norm_num⟩

end WikiPhysics.Spinthariscope
