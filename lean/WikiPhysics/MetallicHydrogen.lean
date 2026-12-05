import WikiPhysics.Basic

/-!
# Metallic hydrogen (מימן מתכתי)

* Weir, Mitchell, Nellis (1996): the gap fell to about 0.3 eV at 140 GPa and ~3000 K.
  k_B·3000 K = 0.2585 eV — just below 0.3 eV, not above it.
* Dias & Silvera (2017): Drude plasma energy 30.1 eV. The free-electron formula
  ħω_p = ħ√(ne²/ε₀mₑ) with n = 6.7 × 10²³ cm⁻³ gives 30–31 eV; one electron per proton
  then means a mass density of about 1.12 g/cm³.
* Specific impulse 1700 s ⇔ exhaust speed g₀·I_sp ≈ 16.7 km/s.
* Reported transitions of solid hydrogen to a metal (2017–2023) lie between 425 and 495 GPa.
  The quantum Monte Carlo molecular-to-atomic transition (447 GPa) is inside; the
  Wigner–Huntington estimate (25 GPa) and the 342 GPa still-insulating point are excluded.
-/

namespace WikiPhysics.MetallicHydrogen

/-- ħ, ε₀ and mₑ to the precision used here (CODATA 2018). -/
def ħ : ℝ := 1.054571817e-34
def ε₀ : ℝ := 8.8541878128e-12
def mₑ : ℝ := 9.1093837015e-31

/-! ## Shock compression, 1996 -/

theorem thermal_energy_3000K : 0.258 < kB * 3000 / e ∧ kB * 3000 / e < 0.259 := by
  unfold kB e; constructor <;> norm_num

/-- k_BT at 3000 K is below the 0.3 eV gap (contrary to "above"). -/
theorem thermal_below_gap : kB * 3000 / e < 0.3 := by
  unfold kB e; norm_num

/-- Activation factor exp(−E_g/2k_BT) with E_g/2k_BT ≈ 0.58: not small, so many carriers. -/
theorem gap_ratio : 0.57 < 0.3 / (2 * (kB * 3000 / e)) ∧ 0.3 / (2 * (kB * 3000 / e)) < 0.59 := by
  unfold kB e; constructor <;> norm_num

/-! ## Plasma frequency, 2017 -/

/-- n = 6.7 × 10²⁹ m⁻³: (30 eV/ħ)² < ne²/(ε₀mₑ) < (31 eV/ħ)². -/
theorem plasma_energy :
    (30 * e / ħ) ^ 2 < 6.7e29 * e ^ 2 / (ε₀ * mₑ) ∧
      6.7e29 * e ^ 2 / (ε₀ * mₑ) < (31 * e / ħ) ^ 2 := by
  unfold e ħ ε₀ mₑ; constructor <;> norm_num

/-- One proton per electron: 6.7 × 10²³ cm⁻³ × 1.6735 × 10⁻²⁴ g ≈ 1.12 g/cm³ —
about 13 times the density of solid H₂ at ambient pressure (0.086 g/cm³). -/
theorem mass_density : 1.12 < (6.7e23 : ℝ) * 1.6735e-24 ∧ (6.7e23 : ℝ) * 1.6735e-24 < 1.13 := by
  constructor <;> norm_num

theorem compression_factor : 13 < (6.7e23 * 1.6735e-24 : ℝ) / 0.086 := by norm_num

/-! ## Rocket propellant -/

theorem exhaust_speed : 16670 < (9.80665 : ℝ) * 1700 ∧ (9.80665 : ℝ) * 1700 < 16672 := by
  constructor <;> norm_num

/-- Against I_sp = 450 s (hydrogen–oxygen), the exhaust speed is 3.7–3.8 times larger. -/
theorem vs_hydrolox : 3.7 < (1700 : ℝ) / 450 ∧ (1700 : ℝ) / 450 < 3.8 := by
  constructor <;> norm_num

/-! ## Metallization pressure -/

/-- Envelope of the reported solid-hydrogen metallization pressures (GPa):
Loubeyre et al. 2020 (425), Ferreira et al. 2023 (477–491), Dias & Silvera 2017 (495). -/
axiom P_metal : ℝ
axiom P_metal_bar : (Bar.mk 425 495).mem P_metal

theorem qmc_within_error_bar : (Bar.mk 425 495).mem 447 := by
  unfold Bar.mem; norm_num

theorem wigner_huntington_excluded : ¬ (Bar.mk 425 495).mem 25 := by
  unfold Bar.mem; norm_num

/-- Narayana et al. (1998) saw no metal at 342 GPa — consistent: below the band. -/
theorem insulating_342_consistent : 342 < P_metal := by
  have := P_metal_bar; unfold Bar.mem at this; linarith [this.1]

theorem wigner_huntington_factor : 17 * 25 ≤ P_metal := by
  have := P_metal_bar; unfold Bar.mem at this; linarith [this.1]

end WikiPhysics.MetallicHydrogen
