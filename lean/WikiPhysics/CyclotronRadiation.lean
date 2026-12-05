import WikiPhysics.Basic

/-!
# קרינת ציקלוטרון — Larmor power, frequency and cooling time

* Larmor power with the magnetic acceleration `a = qvB/m`:
  `P = q⁴B²v²/(6π ε₀ m² c³)`, which equals `σ_T B² v²/(μ₀ c)` with
  `σ_T = q⁴/(6π ε₀² m² c⁴)` and `μ₀ ε₀ c² = 1`.
* Energy decay: `dE/dt = −E/τ`, `τ = 3π ε₀ m³ c³/(q⁴ B²)` (because `P = 2E/τ'` with `E = mv²/2`).
* Electron cyclotron frequency at 1 T: `e/(2π m_e) ≈ 27.99 GHz` (electron mass as an axiom with
  error bar); at the tritium endpoint (18.57 keV), `γ ≈ 1.0363` lowers it to ≈ 27.01 GHz.
* Cooling time of an electron at 1 T: about 2.58 s.
-/

namespace WikiPhysics.CyclotronRadiation
open WikiPhysics

/-- Larmor power equals the Thomson-cross-section form. -/
theorem larmor_eq_thomson (q B v m c ε₀ : ℝ) (hm : m ≠ 0) (hc : c ≠ 0) (he : ε₀ ≠ 0) :
    q ^ 4 * B ^ 2 * v ^ 2 / (6 * Real.pi * ε₀ * m ^ 2 * c ^ 3) =
      (q ^ 4 / (6 * Real.pi * ε₀ ^ 2 * m ^ 2 * c ^ 4)) * B ^ 2 * v ^ 2 / ((1 / (ε₀ * c ^ 2)) * c) := by
  have hp := Real.pi_pos.ne'
  field_simp <;> ring

/-- The (incorrect) form `σ_T B² v² c/μ₀` differs from the correct one by a factor `c²`. -/
theorem wrong_form_ratio (σ B v c μ₀ : ℝ) (hc : c ≠ 0) (hμ : μ₀ ≠ 0) (hB : B ≠ 0) (hv : v ≠ 0)
    (hσ : σ ≠ 0) :
    (σ * B ^ 2 * v ^ 2 * c / μ₀) / (σ * B ^ 2 * v ^ 2 / (μ₀ * c)) = c ^ 2 := by
  field_simp <;> ring

/-- Energy decay: with `P = (q⁴B²/(6πε₀m²c³))·v²` and `E = m v²/2`, `P = E/τ`,
`τ = 3π ε₀ m³ c³/(q⁴ B²)`. -/
theorem decay_time (q B v m c ε₀ : ℝ) (hm : m ≠ 0) (hc : c ≠ 0) (he : ε₀ ≠ 0) (hq : q ≠ 0)
    (hB : B ≠ 0) :
    q ^ 4 * B ^ 2 * v ^ 2 / (6 * Real.pi * ε₀ * m ^ 2 * c ^ 3) =
      (m * v ^ 2 / 2) / (3 * Real.pi * ε₀ * m ^ 3 * c ^ 3 / (q ^ 4 * B ^ 2)) := by
  have hp := Real.pi_pos.ne'
  field_simp <;> ring

/-- Electron cyclotron frequency at 1 T, in GHz. -/
noncomputable def f1T : ℝ := e / (2 * Real.pi * m_e) / 1e9

theorem f1T_bounds : (27.99 : ℝ) < f1T ∧ f1T < 28.00 := by
  obtain ⟨h1, h2⟩ := m_e_bar
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hm : 0 < m_e := by linarith
  have hd : 0 < 2 * Real.pi * m_e := by positivity
  unfold f1T e
  constructor
  · rw [lt_div_iff₀ (by norm_num), lt_div_iff₀ hd]; nlinarith
  · rw [div_lt_iff₀ (by norm_num), div_lt_iff₀ hd]; nlinarith

/-- Lorentz factor at the tritium endpoint and the shifted frequency (GHz). -/
theorem endpoint_ratio : (0.0363 : ℝ) < 18.574 / 510.99895 ∧ 18.574 / 510.99895 < 0.0364 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem endpoint_gamma : (1.0363 : ℝ) < 1 + 18.574 / 510.99895 ∧ 1 + 18.574 / 510.99895 < 1.0364 := by
  obtain ⟨h1, h2⟩ := endpoint_ratio
  constructor <;> linarith

theorem endpoint_frequency : (27.00 : ℝ) < 27.99249 / (1 + 18.574 / 510.99895) ∧
    27.99249 / (1 + 18.574 / 510.99895) < 27.02 := by
  obtain ⟨h1, h2⟩ := endpoint_ratio
  have hpos : (0 : ℝ) < 1 + 18.574 / 510.99895 := by linarith
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

/-- Cooling time at 1 T (s): `3π ε₀ m³ c³/e⁴` with `ε₀ = 8.8541878e-12`, `m = 9.1093837e-31`. -/
theorem cooling_time :
    (2.57 : ℝ) < 3 * 3.1416 * 8.8541878e-12 * (9.1093837e-31) ^ 3 * (299792458 : ℝ) ^ 3 / (1.602176634e-19) ^ 4 ∧
    3 * 3.1415 * 8.8541878e-12 * (9.1093837e-31) ^ 3 * (299792458 : ℝ) ^ 3 / (1.602176634e-19) ^ 4 < (2.59 : ℝ) := by
  constructor <;> norm_num

end WikiPhysics.CyclotronRadiation
