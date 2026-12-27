import WikiPhysics.Basic

/-!
# Photon energy (אנרגיית פוטון)

**Experimental axioms**
* wavelength of the annihilation radiation by crystal diffraction, `24.271 ± 0.010` milliångström
  (DuMond, Lind and Watson 1949; published error): `h/(mₑ c)` is proved to lie inside, for every electron mass
  allowed by the CODATA bar of `WikiPhysics.Basic`;
* Millikan's 1916 photoelectric value `h = 6.57 × 10⁻³⁴ J s ± 0.5 %` (his own estimate): the exact SI value lies
  **outside** this bar.

Also checked with the exact SI constants: `hc/e`, photon energies in the table, thermal comparison, a worked
photoelectric extraction of `h/e`, photon rates, photosynthesis, silicon, Doppler factor at 0.6c.
-/

namespace WikiPhysics.PhotonEnergy

open Real

noncomputable section

/-- `hc/e` in eV nm -/
def hcE : ℝ := h * c / WikiPhysics.e * 1e9
theorem hcE_value : |hcE - 1239.842| < 0.0001 := by
  unfold hcE h c WikiPhysics.e; rw [abs_lt]; constructor <;> norm_num
def E (nm : ℝ) : ℝ := hcE / nm
theorem h_alpha : |E 656.3 - 1.889| < 0.001 := by
  unfold E hcE h c WikiPhysics.e; rw [abs_lt]; constructor <;> norm_num
theorem visible : |E 400 - 3.10| < 0.01 ∧ |E 700 - 1.771| < 0.001 := by
  unfold E hcE h c WikiPhysics.e; constructor <;> rw [abs_lt] <;> constructor <;> norm_num
theorem uv : |E 250 - 4.96| < 0.01 ∧ |E 344 - 3.60| < 0.01 := by
  unfold E hcE h c WikiPhysics.e; constructor <;> rw [abs_lt] <;> constructor <;> norm_num
theorem fm_radio : |h * 1e8 / WikiPhysics.e - 4.136e-7| < 0.001e-7 := by
  unfold h WikiPhysics.e; rw [abs_lt]; constructor <;> norm_num
/-- a 1 GHz photon against `k_B T` at 298.15 K -/
theorem phone : |kB * 298.15 / (h * 1e9) - 6212| < 1 := by
  unfold h kB; rw [abs_lt]; constructor <;> norm_num
theorem lhaaso : |(1.4e15 : ℝ) * WikiPhysics.e - 2.24e-4| < 0.01e-4 := by
  unfold WikiPhysics.e; rw [abs_lt]; constructor <;> norm_num

/-! ## Annihilation radiation -/

axiom lamAnn : ℝ
/-- metres -/
axiom lamAnn_bar : (pm 24.271e-13 0.010e-13).mem lamAnn
theorem annihilation_within_error_bar : (pm 24.271e-13 0.010e-13).mem (h / (m_e * c)) := by
  have h1 := m_e_bar.1; have h2 := m_e_bar.2
  have hp : 0 < m_e * c := mul_pos m_e_pos (by unfold c; norm_num)
  constructor
  · show (24.271e-13 : ℝ) - 0.010e-13 ≤ h / (m_e * c)
    rw [le_div_iff₀ hp]
    have a : (24.271e-13 - 0.010e-13 : ℝ) * (m_e * c) ≤ (24.271e-13 - 0.010e-13) * (9.1093837167e-31 * c) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul_of_nonneg_right h2 (by unfold c; norm_num)
    refine le_trans a ?_
    unfold h c; norm_num
  · show h / (m_e * c) ≤ (24.271e-13 : ℝ) + 0.010e-13
    rw [div_le_iff₀ hp]
    have a : (24.271e-13 + 0.010e-13 : ℝ) * (9.1093837111e-31 * c) ≤ (24.271e-13 + 0.010e-13) * (m_e * c) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul_of_nonneg_right h1 (by unfold c; norm_num)
    refine le_trans ?_ a
    unfold h c; norm_num

/-! ## Photoelectric effect -/

axiom hMillikan : ℝ
axiom hMillikan_bar : (pm 6.57e-34 0.033e-34).mem hMillikan
theorem exact_h_outside_error_bar : hMillikan < h := by
  have h1 : hMillikan ≤ (6.57e-34 : ℝ) + 0.033e-34 := hMillikan_bar.2
  refine lt_of_le_of_lt h1 ?_
  unfold h; norm_num
theorem sodium : |E 404.7 - 2.28 - 0.784| < 0.001 ∧ |E 365.0 - 2.28 - 1.117| < 0.001 ∧ E 546.1 < 2.28 := by
  unfold E hcE h c WikiPhysics.e
  refine ⟨?_, ?_, by norm_num⟩ <;> rw [abs_lt] <;> constructor <;> norm_num
theorem slope : |((1.117 : ℝ) - 0.784) / ((8.214 - 7.408) * 1e14) - 4.13e-15| < 0.01e-15 := by
  rw [abs_lt]; constructor <;> norm_num

/-! ## Rates and efficiencies -/

theorem mean_solar_photon : |2.7012 * kB * 5772 / WikiPhysics.e - 1.3436| < 0.0001 := by
  unfold kB WikiPhysics.e; rw [abs_lt]; constructor <;> norm_num
theorem solar_rate : |1361 / (2.7012 * kB * 5772) - 6.32e21| < 0.01e21 := by
  unfold kB; rw [abs_lt]; constructor <;> norm_num
theorem radio_rate : |1e4 / (h * 1e8) - 1.51e29| < 0.01e29 := by unfold h; rw [abs_lt]; constructor <;> norm_num
theorem photosynthesis : |(2.87e6 / NA) / (48 * (h * c / 700e-9)) - 0.35| < 0.001 := by
  unfold NA h c; rw [abs_lt]; constructor <;> norm_num
theorem silicon : |hcE / 1.12 - 1107| < 0.1 ∧ |(1.12 : ℝ) / 2.5 - 0.45| < 0.003 := by
  unfold hcE h c WikiPhysics.e; constructor <;> rw [abs_lt] <;> constructor <;> norm_num
/-- receding at 0.6c halves the energy -/
theorem doppler : √((1 - 0.6 : ℝ) / (1 + 0.6)) = 1 / 2 := by
  rw [show (1 - 0.6 : ℝ) / (1 + 0.6) = (1 / 2) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)
theorem pound_rebka : |9.81 * 22.5 / c ^ 2 - 2.46e-15| < 0.01e-15 := by unfold c; rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.PhotonEnergy
