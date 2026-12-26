import WikiPhysics.Basic

/-!
# Dispersion measure (מידת נפיצה)

* **Experimental axioms.** The electron mass `m_e` (CODATA 2022, from `WikiPhysics.Basic`)
  and the fine-structure constant, CODATA 2022: α = 7.2973525643(11) × 10⁻³.
* **Propagation only.** The dispersion constant `k_DM = α h/(4π² m_e)`, converted to
  s MHz² pc⁻¹ cm³ with 1 pc = 3.0856775814913673 × 10¹⁶ m, lies between 4148.80 and
  4148.81 for every α and m_e in their bars (π bounded by `Real.pi_gt_d6`, `Real.pi_lt_d6`).
  It is not compared with an independent measurement.
* **Algebra.** The identity `e²/(8π²ε₀ m_e c) = α h/(4π² m_e)` when `e²/(4πε₀) = α ħ c`,
  `ħ = h/(2π)`; the Crab delay between 400 and 1400 MHz, 1.35 s; and the mean field
  `1.232 · 50/100 = 0.616 μG`.
-/

namespace WikiPhysics.DispersionMeasure

axiom alpha_fs : ℝ
axiom alpha_fs_bar : (pm 7.2973525643e-3 0.0000000011e-3).mem alpha_fs

noncomputable def k_DM : ℝ :=
  alpha_fs * h / (4 * Real.pi ^ 2 * m_e) * 3.0856775814913673e22 / 1e12

theorem k_DM_bounds : 4148.80 < k_DM ∧ k_DM < 4148.81 := by
  obtain ⟨a1, a2⟩ := alpha_fs_bar
  simp only [pm] at a1 a2
  obtain ⟨m1, m2⟩ := m_e_bar
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hp : 0 < Real.pi := Real.pi_pos
  have hm : 0 < m_e := m_e_pos
  have hpp1 : (3.141592:ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have hpp2 : Real.pi ^ 2 < (3.141593:ℝ) ^ 2 := by nlinarith
  have hD : 0 < 4 * Real.pi ^ 2 * m_e := by positivity
  have hlo : 4 * Real.pi ^ 2 * m_e > 4 * 3.141592 ^ 2 * 9.1093837111e-31 := by nlinarith
  have hhi : 4 * Real.pi ^ 2 * m_e < 4 * 3.141593 ^ 2 * 9.1093837167e-31 := by nlinarith
  unfold k_DM h
  constructor
  · rw [lt_div_iff₀ (by norm_num), div_mul_eq_mul_div, lt_div_iff₀ hD]
    nlinarith
  · rw [div_lt_iff₀ (by norm_num), div_mul_eq_mul_div, div_lt_iff₀ hD]
    nlinarith

theorem constant_identity (eps0 me c' h' α e' : ℝ) (he : eps0 ≠ 0) (hm : me ≠ 0) (hc : c' ≠ 0)
    (hpi : Real.pi ≠ 0) (hfs : e' ^ 2 / (4 * Real.pi * eps0) = α * (h' / (2 * Real.pi)) * c') :
    e' ^ 2 / (8 * Real.pi ^ 2 * eps0 * me * c') = α * h' / (4 * Real.pi ^ 2 * me) := by
  have : e' ^ 2 / (8 * Real.pi ^ 2 * eps0 * me * c')
      = (e' ^ 2 / (4 * Real.pi * eps0)) / (2 * Real.pi * me * c') := by
    first
    | (field_simp; ring)
    | field_simp
  rw [this, hfs]
  first
  | (field_simp; ring)
  | field_simp

theorem crab_delay :
    (1.35:ℝ) < 4148.8 * 56.77 * (1 / 400 ^ 2 - 1 / 1400 ^ 2) ∧
    (4148.8:ℝ) * 56.77 * (1 / 400 ^ 2 - 1 / 1400 ^ 2) < 1.36 := by
  constructor <;> norm_num

theorem mean_field : (1.232:ℝ) * 50 / 100 = 0.616 := by norm_num

end WikiPhysics.DispersionMeasure
