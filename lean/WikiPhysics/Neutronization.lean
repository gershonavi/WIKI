import WikiPhysics.Basic

/-!
# Neutronization (נייטרוניזציה)

* **Experimental axioms.** CODATA 2018: neutron–proton mass difference
  (m_n − m_p)c² = 1.29333236(46) MeV, and the electron rest energy
  m_e c² = 0.51099895000(15) MeV.
* **Propagation only.** The electron Fermi momentum at the threshold of
  p + e⁻ → n + ν, `p_F c = √(Δ² − (m_e c²)²)`, lies between 1.1880 and 1.1882 MeV for all
  values in the bars. No measured threshold density exists to compare with (it is a
  prediction for degenerate matter).
* **Arithmetic and algebra.** The threshold density for μ_e = 1,
  `(p_F/ħc)³/(3π²) · m_u`, with p_F c = 1.1881 MeV, lies between 1.2 × 10⁷ and
  1.25 × 10⁷ g/cm³; in the ultra-relativistic limit, `p_n = 2 p_p` gives `n_n/n_p = 8`
  (proton fraction 1/9).
-/

namespace WikiPhysics.Neutronization

axiom Delta_np : ℝ
axiom Delta_np_bar : (pm 1.29333236 0.00000046).mem Delta_np
axiom me_c2 : ℝ
axiom me_c2_bar : (pm 0.51099895000 0.00000000015).mem me_c2

noncomputable def pF_thr : ℝ := Real.sqrt (Delta_np ^ 2 - me_c2 ^ 2)

theorem pF_thr_bounds : 1.1880 < pF_thr ∧ pF_thr < 1.1882 := by
  obtain ⟨d1, d2⟩ := Delta_np_bar
  obtain ⟨e1, e2⟩ := me_c2_bar
  simp only [pm] at d1 d2 e1 e2
  have hd1 : (1.29333190:ℝ) ^ 2 ≤ Delta_np ^ 2 := by nlinarith
  have hd2 : Delta_np ^ 2 ≤ (1.29333282:ℝ) ^ 2 := by nlinarith
  have he1 : (0.51099894985:ℝ) ^ 2 ≤ me_c2 ^ 2 := by nlinarith
  have he2 : me_c2 ^ 2 ≤ (0.51099895015:ℝ) ^ 2 := by nlinarith
  unfold pF_thr
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; nlinarith
  · rw [Real.sqrt_lt' (by norm_num)]; nlinarith

theorem threshold_density :
    (1.2e7:ℝ) < (1.1881 / 197.327) ^ 3 / (3 * Real.pi ^ 2) * 1e39 * 1.66054e-24 ∧
    (1.1881 / 197.327) ^ 3 / (3 * Real.pi ^ 2) * 1e39 * 1.66054e-24 < (1.25e7:ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp1 : (3.1415:ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have hp2 : Real.pi ^ 2 < (3.1416:ℝ) ^ 2 := by nlinarith
  have hpos : (0:ℝ) < 3 * Real.pi ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

theorem ultra_relativistic_ratio (p : ℝ) (hp : p ≠ 0) : (2 * p) ^ 3 / p ^ 3 = 8 := by
  have : p ^ 3 ≠ 0 := pow_ne_zero 3 hp
  first
  | (field_simp; ring)
  | field_simp

theorem proton_fraction : (1:ℝ) / (1 + 8) = 1 / 9 := by norm_num

end WikiPhysics.Neutronization
