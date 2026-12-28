import WikiPhysics.Basic

/-!
# Positron — פוזיטרון

* `two_roots`: E² = p² + m² has the solutions ±√(p² + m²), and |E| ≥ m, so the gap is 2m.
* `not_a_proton`: a proton with 23 MeV/c would have 0.28 MeV; `track_momentum`: 300·1.5·0.14 = 63.
* `equal_photons`: total momentum zero gives two photons of energy m each; `no_single_photon`.
* `beta_plus`: 1.656 − 1.022 = 0.634 MeV; `potassium`, `decay_one_hour`, `time_of_flight`, `positronium_binding`: worked numbers.

**Experimental axiom**: the wavelength of annihilation radiation, 2.4271 ± 0.0010 pm (DuMond, Lind and Watson 1949, published
bar, entered from memory). `annihilation_within_error_bar`: h/(m_e c), with the electron mass of CODATA (axiom `m_e_bar` of `Basic`), falls in
the bar. `heavier_excluded`: a positron 1 % heavier than the electron would give a mean photon wavelength outside the bar.

**Not checked:** Dirac's equation, the threshold 4m on an electron, PET resolution.
-/

namespace WikiPhysics.Positron

noncomputable section

theorem two_roots (E p m : ℝ) (hm : 0 < m) (h : E ^ 2 = p ^ 2 + m ^ 2) :
    (E = Real.sqrt (p ^ 2 + m ^ 2) ∨ E = -Real.sqrt (p ^ 2 + m ^ 2)) ∧ m ≤ |E| := by
  have hs : Real.sqrt (p ^ 2 + m ^ 2) = |E| := by rw [← h, Real.sqrt_sq_eq_abs]
  constructor
  · rw [hs]
    rcases abs_choice E with h1 | h1
    · left; exact h1.symm
    · right; linarith
  · rw [← hs]
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg p]

theorem track_momentum : (300 * 1.5 * 0.14 : ℝ) = 63 ∧ |23 ^ 2 / (2 * 938.272) - (0.28 : ℝ)| < 0.01 := by
  constructor
  · norm_num
  · rw [abs_lt]; constructor <;> norm_num

/-- photon energies E₁, E₂ (c = 1) emitted along one line: total energy 2m, total momentum 0 -/
theorem equal_photons (E1 E2 m : ℝ) (energy : E1 + E2 = 2 * m) (momentum : E1 - E2 = 0) : E1 = m ∧ E2 = m := by
  constructor <;> linarith

theorem no_single_photon (E m : ℝ) (hm : 0 < m) (energy : E = 2 * m) (momentum : E = 0) : False := by linarith

theorem beta_plus : (1.656 - 2 * 0.511 : ℝ) = 0.634 := by norm_num

theorem potassium : |140 / 39.0983 * 6.02214e23 * 1.17e-4 * 0.693147 / (1.248e9 * 3.15576e7) - (4440 : ℝ)| < 5 ∧
    |4440 * 1e-5 * 86400 - (3836 : ℝ)| < 1 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

/-- 2^(−60/110) = x means x¹¹ = 2⁻⁶ -/
theorem decay_one_hour : (0.685 : ℝ) ^ 11 < (1 / 2) ^ 6 ∧ (1 / 2 : ℝ) ^ 6 < 0.686 ^ 11 := by constructor <;> norm_num

theorem time_of_flight : |c * 400e-12 / 2 - 0.06| < 0.0001 := by unfold c; rw [abs_lt]; constructor <;> norm_num

theorem positronium_binding (m : ℝ) (hm : 0 < m) : m * m / (m + m) = m / 2 := by
  first | (field_simp; done) | (field_simp; ring)

axiom lambda_ann : ℝ
/-- picometres -/
axiom lambda_ann_bar : (pm 2.4271 0.0010).mem lambda_ann

theorem annihilation_within_error_bar : (pm 2.4271 0.0010).mem (h / (m_e * c) * 1e12) := by
  obtain ⟨a, b⟩ := m_e_bar
  have hm := m_e_pos
  have hp : 0 < m_e * c := by unfold c; positivity
  have e1 : h / (m_e * c) * 1e12 = h * 1e12 / (m_e * c) := by ring
  constructor
  · show (2.4271 - 0.0010 : ℝ) ≤ _
    rw [e1, le_div_iff₀ hp]
    unfold h c; linarith
  · show _ ≤ (2.4271 + 0.0010 : ℝ)
    rw [e1, div_le_iff₀ hp]
    unfold h c; linarith

/-- if the positron were 1 % heavier, each photon would carry (1 + 1.01)/2 electron masses -/
theorem heavier_excluded : h / (1.005 * m_e * c) * 1e12 < lambda_ann := by
  obtain ⟨a, _⟩ := lambda_ann_bar
  obtain ⟨m1, _⟩ := m_e_bar
  have hm := m_e_pos
  have hp : 0 < 1.005 * m_e * c := by unfold c; positivity
  have e1 : h / (1.005 * m_e * c) * 1e12 = h * 1e12 / (1.005 * m_e * c) := by ring
  have h1 : h * 1e12 / (1.005 * m_e * c) < 2.42 := by
    rw [div_lt_iff₀ hp]; unfold h c; linarith
  have h2 : (2.42 : ℝ) < 2.4271 - 0.0010 := by norm_num
  rw [e1]
  exact lt_trans h1 (lt_of_lt_of_le h2 a)

end

end WikiPhysics.Positron
