import WikiPhysics.Basic

/-!
# Ohmic contact (מגע אוהמי)

* Schottky–Mott: Φ_B = Φ_m − χ. Aluminium (Φ_m = 4.28 eV) on n-Si (χ = 4.05 eV): 0.23 eV. Measured barriers for
  Al/n-Si cluster around 0.72 eV (we take 0.72 ± 0.05 eV for the spread of reported values). Schottky–Mott is
  excluded; so is pinning at mid-gap (0.56 eV); pinning at the charge-neutrality level 0.36 eV above the
  valence band (Tersoff), Φ_B = 1.12 − 0.36 = 0.76 eV, is inside the bar.
* Thermionic emission: lowering the barrier by 0.42 eV at 300 K (kT = 0.02585 eV) multiplies the current by
  exp(16.25) > exp 16 > 8·10⁶.
* Depletion width W² = 2εV/(qN): for N = 10¹⁶ cm⁻³ and 0.72 V in Si, W ≈ 305 nm; 10⁴ times more doping makes W
  100 times thinner (3 nm).
* Tunnelling energy E₀₀ = (ħ/2)√(N/(m*ε)) for n-Si, N = 10²⁰ cm⁻³, m* = 0.26 mₑ: 0.106 – 0.107 eV ≫ kT.
* Transmission-line example: R_T = 2 + L (Ω, L in µm, W = 100 µm, R_sh = 100 Ω/□) gives R_c = 1 Ω,
  L_T = 1 µm, ρ_c = R_sh L_T² = 10⁻⁶ Ω cm².
* A 20 nm × 20 nm transistor contact with ρ_c = 10⁻⁹ Ω cm² has R = 250 Ω.
* Charging a capacitor through any resistor dissipates (V²/R)(RC/2) = CV²/2, independent of R.
-/

namespace WikiPhysics.OhmicContact

theorem schottky_mott_Al : (4.28 : ℝ) - 4.05 = 0.23 := by norm_num

axiom phiB_Al : ℝ
axiom phiB_Al_bar : (pm 0.72 0.05).mem phiB_Al

theorem schottky_mott_excluded : ¬ (pm 0.72 0.05).mem (4.28 - 4.05) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem midgap_pinning_excluded : ¬ (pm 0.72 0.05).mem (1.12 / 2) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem cnl_pinning_within_error_bar : (pm 0.72 0.05).mem (1.12 - 0.36) := by
  constructor <;> norm_num

theorem exp16_large : (8e6 : ℝ) < Real.exp 16 := by
  have h1 := Real.exp_one_gt_d9
  have h2 : Real.exp 16 = Real.exp 1 ^ 16 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h2]
  have h3 : (2.7182818283 : ℝ) ^ 16 < Real.exp 1 ^ 16 :=
    pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have h4 : (8e6 : ℝ) < 2.7182818283 ^ 16 := by norm_num
  linarith

theorem barrier_ratio : 16 < (0.72 - 0.30) / (0.02585 : ℝ) := by norm_num

theorem depletion_width (w : ℝ) (hw : 0 < w)
    (h : w ^ 2 = 2 * 11.7 * 8.8541878128e-14 * 0.72 / (1.602176634e-19 * 1e16)) :
    3.05e-5 < w ∧ w < 3.06e-5 := by
  constructor
  · by_contra hn; push_neg at hn
    have := pow_le_pow_left₀ hw.le hn 2
    rw [h] at this; norm_num at this
  · by_contra hn; push_neg at hn
    have := pow_le_pow_left₀ (by norm_num) hn 2
    rw [h] at this; norm_num at this

theorem depletion_scaling : Real.sqrt (1e20 / 1e16) = 100 := by
  rw [show (1e20 : ℝ) / 1e16 = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem E00 (e : ℝ) (he : 0 < e)
    (h : e ^ 2 = (1.054571817e-34 / 2) ^ 2 * (1e26 / (0.26 * 9.1093837e-31 * 11.7 * 8.8541878128e-12))) :
    0.106 < e ∧ e < 0.107 := by
  constructor
  · by_contra hn; push_neg at hn
    have := pow_le_pow_left₀ he.le hn 2
    rw [h] at this; norm_num at this
  · by_contra hn; push_neg at hn
    have := pow_le_pow_left₀ (by norm_num) hn 2
    rw [h] at this; norm_num at this

theorem field_emission_regime : (0.02585 : ℝ) * 4 < 0.106 := by norm_num

/-- TLM: R_T(L) = 2 R_c + R_sh L / W, with W = 100 µm, R_sh = 100 Ω/□ ⇒ slope 1 Ω/µm. -/
theorem tlm_points : ((2 : ℝ) + 100 * 5 / 100, (2 : ℝ) + 100 * 40 / 100) = (7, 42) := by norm_num

theorem tlm_extraction : (2 : ℝ) / 2 = 1 ∧ (1 : ℝ) * 100e-4 / 100 = 1e-4 ∧ (100 : ℝ) * (1e-4) ^ 2 = 1e-6 := by
  norm_num

theorem nano_contact : (1e-9 : ℝ) / (20e-7 * 20e-7) = 250 := by norm_num

theorem capacitor_energy (V R C : ℝ) (hR : R ≠ 0) : V ^ 2 / R * (R * C / 2) = C * V ^ 2 / 2 := by
  field_simp

end WikiPhysics.OhmicContact
