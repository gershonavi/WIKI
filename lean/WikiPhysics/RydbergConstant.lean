import WikiPhysics.Basic

/-!
# Rydberg constant — worked numbers

CODATA 2022: R∞ = 10 973 731.568 157 m⁻¹, cR∞ = 3.289 841 960 2500 × 10¹⁵ Hz,
hcR∞ = 13.605 693 122 990 eV, m_p/m_e = 1836.152 673 43.
Reduced-mass correction R_M = R∞ / (1 + m_e/M); Bohr/Rydberg formula
1/λ = R_M (1/n₁² − 1/n₂²).
-/

namespace WikiPhysics.RydbergConstant

def Rinf : ℝ := 10973731.568157          -- m⁻¹
def mp_me : ℝ := 1836.15267343
def md_me : ℝ := 3670.48296788
noncomputable def RH : ℝ := Rinf / (1 + 1 / mp_me)
noncomputable def RD : ℝ := Rinf / (1 + 1 / md_me)

/-- Balmer α: 1/2² − 1/3² = 5/36. -/
theorem balmer_alpha : (1 : ℝ) / 2 ^ 2 - 1 / 3 ^ 2 = 5 / 36 := by norm_num

/-- Lyman α: 1/1² − 1/2² = 3/4. -/
theorem lyman_alpha : (1 : ℝ) / 1 ^ 2 - 1 / 2 ^ 2 = 3 / 4 := by norm_num

/-- The hydrogen Rydberg constant: R_H ∈ (10 967 758, 10 967 759) m⁻¹. -/
theorem RH_bounds : (10967758 : ℝ) < RH ∧ RH < 10967759 := by
  unfold RH Rinf mp_me; constructor <;> norm_num

/-- A heavier nucleus gives a larger R_M (isotope shift): for 0 < M₁ < M₂,
R/(1 + m/M₁) < R/(1 + m/M₂). -/
theorem reduced_mass_monotone (R m M1 M2 : ℝ) (hR : 0 < R) (hm : 0 < m) (h1 : 0 < M1)
    (h12 : M1 < M2) : R / (1 + m / M1) < R / (1 + m / M2) := by
  have h2 : 0 < M2 := by linarith
  have a : m / M2 < m / M1 := div_lt_div_of_pos_left hm h1 h12
  exact div_lt_div_of_pos_left hR (by positivity) (by linarith)

/-- Deuterium: R_D > R_H. -/
theorem RD_gt_RH : RH < RD := by
  unfold RH RD
  exact reduced_mass_monotone Rinf 1 mp_me md_me (by unfold Rinf; norm_num) one_pos
    (by unfold mp_me; norm_num) (by unfold mp_me md_me; norm_num)

/-- Hα (vacuum) with the reduced mass: λ = 36/(5 R_H) ∈ (656.469, 656.470) nm. -/
theorem halpha_H : (656.469 : ℝ) < 36e9 / (5 * RH) ∧ 36e9 / (5 * RH) < (656.470 : ℝ) := by
  unfold RH Rinf mp_me; constructor <;> norm_num

/-- Hα of deuterium ∈ (656.290, 656.292) nm: shifted by 0.179 nm (1.79 Å), Urey 1932. -/
theorem halpha_D : (656.290 : ℝ) < 36e9 / (5 * RD) ∧ 36e9 / (5 * RD) < (656.292 : ℝ) := by
  unfold RD Rinf md_me; constructor <;> norm_num

/-- With an infinitely heavy nucleus Hα would be at 656.112 nm. -/
theorem halpha_inf : (656.112 : ℝ) < 36e9 / (5 * Rinf) ∧ 36e9 / (5 * Rinf) < (656.113 : ℝ) := by
  unfold Rinf; constructor <;> norm_num

/-- Ionization energy of hydrogen (Bohr, reduced mass): 13.605 693 / (1 + m_e/m_p) ∈ (13.5982, 13.5983) eV. -/
theorem ionization_H : (13.5982 : ℝ) < 13.605693122990 / (1 + 1 / mp_me) ∧
    13.605693122990 / (1 + 1 / mp_me) < (13.5983 : ℝ) := by
  unfold mp_me; constructor <;> norm_num

/-- 1/R∞ = 4π a₀/α: with a₀ = 5.291 772 105 44 × 10⁻¹¹ m and 1/α = 137.035 999 177,
4π a₀/α ∈ (9.1126 × 10⁻⁸, 9.1128 × 10⁻⁸) m, and 1/R∞ is in the same interval. -/
theorem inverse_R_bohr_radius :
    (9.1126e-8 : ℝ) < 4 * Real.pi * 5.29177210544e-11 * 137.035999177 ∧
    4 * Real.pi * 5.29177210544e-11 * 137.035999177 < (9.1128e-8 : ℝ) ∧
    (9.1126e-8 : ℝ) < 1 / Rinf ∧ 1 / Rinf < (9.1128e-8 : ℝ) := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  refine ⟨by nlinarith, by nlinarith, ?_, ?_⟩ <;> unfold Rinf <;> norm_num

/-- Bohr (reduced mass) prediction of the 1S–2S frequency, ¾ cR_H (Hz). -/
noncomputable def bohr12 : ℝ := 0.75 * 3.2898419602500e15 / (1 + 1 / mp_me)

theorem bohr12_bounds : (2466038.4e9 : ℝ) < bohr12 ∧ bohr12 < (2466038.5e9 : ℝ) := by
  unfold bohr12 mp_me; constructor <;> norm_num

/-- Measured hydrogen Hα wavelength in vacuum (nm); the bar covers the fine-structure
spread of the components (NIST ASD). -/
axiom halpha_measured : ℝ
axiom halpha_measured_mem : (pm 656.46 0.02).mem halpha_measured

/-- The reduced-mass Rydberg formula lies inside the error bar. -/
theorem reduced_mass_within_error_bar : (pm 656.46 0.02).mem (36e9 / (5 * RH)) := by
  obtain ⟨h1, h2⟩ := halpha_H
  constructor
  · change (656.46 : ℝ) - 0.02 ≤ _; linarith
  · change _ ≤ (656.46 : ℝ) + 0.02; linarith

/-- An infinitely heavy nucleus (R∞) is excluded: 656.112 nm is 0.35 nm off. -/
theorem infinite_mass_excluded : ¬ (pm 656.46 0.02).mem (36e9 / (5 * Rinf)) := by
  unfold Rinf; rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Measured 1S–2S frequency of hydrogen (Hz), Parthey et al. 2011. -/
axiom f1S2S : ℝ
axiom f1S2S_measured : (pm 2466061413187035 10).mem f1S2S

/-- The bare Bohr model misses the 1S–2S frequency by ≈ 23 GHz: excluded. -/
theorem bohr_1S2S_excluded : ¬ (pm 2466061413187035 10).mem bohr12 := by
  unfold bohr12 mp_me; rintro ⟨h1, h2⟩; revert h1 h2; norm_num

end WikiPhysics.RydbergConstant
