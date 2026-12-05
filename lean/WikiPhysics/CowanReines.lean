import WikiPhysics.Basic

/-!
# ניסוי קואן–ריינס — kinematics and rates

* Threshold of inverse beta decay `ν̄ + p → n + e⁺` on a proton at rest:
  `E_th = ((m_n + m_e)² − m_p²)/(2 m_p) ≈ 1.806 MeV`.
* Visible prompt energy: `E_e+ + 2 m_e ≈ E_ν − (m_n − m_p) + m_e = E_ν − 0.782 MeV`.
* `6·10⁻⁴⁴ cm²` is `6·10⁻²⁰` barn — twenty orders of magnitude below a barn.
* Positron annihilation photons: `m_e c² ≈ 511.0 keV` from the electron mass (axiom with error bar).
* Rate before efficiencies: 200 kg of water, flux `5·10¹³ cm⁻² s⁻¹`, σ = `6.3·10⁻⁴⁴ cm²`.
-/

namespace WikiPhysics.CowanReines
open WikiPhysics

/-- Masses in MeV/c² (CODATA, rounded). -/
def mn : ℝ := 939.56542
def mp : ℝ := 938.27209
def me' : ℝ := 0.51099895

/-- Threshold energy (MeV). -/
noncomputable def Eth : ℝ := ((mn + me') ^ 2 - mp ^ 2) / (2 * mp)

theorem threshold : (1.805 : ℝ) < Eth ∧ Eth < 1.807 := by
  unfold Eth mn mp me'; constructor <;> norm_num

/-- Prompt visible energy offset `m_n − m_p − m_e ≈ 0.782 MeV`. -/
theorem prompt_offset : (0.782 : ℝ) < mn - mp - me' ∧ mn - mp - me' < 0.783 := by
  unfold mn mp me'; constructor <;> norm_num

/-- `6·10⁻⁴⁴ cm² = 6·10⁻²⁰ b`. -/
theorem barns : (6e-44 : ℝ) / 1e-24 = 6e-20 := by norm_num

/-- Electron rest energy in keV, from the electron mass (axiom with error bar in `Basic`). -/
noncomputable def annihilation_keV : ℝ := m_e * c ^ 2 / e / 1000

theorem annihilation_511 : (510.99 : ℝ) < annihilation_keV ∧ annihilation_keV < 511.00 := by
  obtain ⟨h1, h2⟩ := m_e_bar
  unfold annihilation_keV c e
  constructor
  · rw [lt_div_iff₀ (by norm_num), lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num), div_lt_iff₀ (by norm_num)]; nlinarith

/-- Protons in 200 kg of water: `200 000 g / 18.015 g/mol × 2 × 6.022·10²³ ≈ 1.34·10²⁸`. -/
theorem protons : (1.33e28 : ℝ) < 200000 / 18.015 * 2 * 6.02214076e23 ∧
    200000 / 18.015 * 2 * 6.02214076e23 < (1.34e28 : ℝ) := by
  constructor <;> norm_num

/-- Interactions per hour before detection efficiency: `N_p φ σ × 3600 ≈ 150`. -/
theorem raw_rate : (150 : ℝ) < 1.337e28 * 5e13 * 6.3e-44 * 3600 ∧
    1.337e28 * 5e13 * 6.3e-44 * 3600 < (152 : ℝ) := by
  constructor <;> norm_num

end WikiPhysics.CowanReines
