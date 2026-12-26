import WikiPhysics.Basic

/-!
# Tesla (unit) — טסלה (יחידה)

Checks of the worked numbers in the article:
* `lorentz_unit`: `F = q v B` with q = 1 C, v = 1 m/s, B = 1 T gives 1 N;
* `gauss`: 1 T = 10⁴ G; `gamma_unit`: 1 γ = 10⁻⁵ G = 10⁻⁹ T;
* `cyclotron_electron`: `eB/(2π m_e)` for B = 1 T ∈ (27.99, 28.00) GHz (CODATA bar on m_e);
* `mri_frequencies`: 42.577478 MHz/T × 1.5 T and × 3 T;
* `schwinger_field`: `m_e²c²/(eħ) ∈ (4.41, 4.42)·10⁹ T`;
* `flux_quanta_per_m2`: `2e/h ∈ (4.8359, 4.8360)·10¹⁴` flux quanta per tesla·m²;
* `electron_gyroradius`: a 1 keV electron in 1 T: `r = m_e v/(eB)` with `v² = 2E/m_e`
  satisfies `r² = 2 m_e E/(eB)²`, and `r ∈ (106, 107)` µm.

**Experimental axiom (published bar).** The magnetic constant after the 2019 SI revision,
`μ₀ ∈ [1.25663706107, 1.25663706147]·10⁻⁶ N/A²` (CODATA 2022: 1.25663706127(20)·10⁻⁶).
`energy_density_1T`: `B²/(2μ₀)` at 1 T lies in (397887, 397888) J/m³;
`wire_field`: `μ₀ I/(2πr)` for 1 A at 1 cm lies in (19.999, 20.001) µT.
-/

namespace WikiPhysics.TeslaUnit

open Real

theorem lorentz_unit : (1 : ℝ) * 1 * 1 = 1 := by norm_num
theorem gauss : (1 : ℝ) = 1e4 * 1e-4 := by norm_num
theorem gamma_unit : (1e-5 : ℝ) * 1e-4 = 1e-9 := by norm_num

theorem cyclotron_electron : (27.99e9 : ℝ) < e * 1 / (2 * π * m_e) ∧ e * 1 / (2 * π * m_e) < 28.00e9 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  obtain ⟨m1, m2⟩ := m_e_bar
  have hm := m_e_pos
  have a1 : (3.1415 : ℝ) * 9.1093837111e-31 ≤ π * m_e := mul_le_mul p1.le m1 (by norm_num) Real.pi_pos.le
  have a2 : π * m_e ≤ (3.1416 : ℝ) * 9.1093837167e-31 := mul_le_mul p2.le m2 hm.le (by norm_num)
  have hd : 0 < 2 * π * m_e := by positivity
  have r : 2 * π * m_e = 2 * (π * m_e) := by ring
  rw [r] at hd ⊢
  constructor
  · rw [lt_div_iff₀ hd]; unfold e; nlinarith
  · rw [div_lt_iff₀ hd]; unfold e; nlinarith

theorem mri_frequencies : (42.577478 : ℝ) * 1.5 = 63.866217 ∧ (42.577478 : ℝ) * 3 = 127.732434 := by
  norm_num

theorem schwinger_field : (4.41e9 : ℝ) < m_e ^ 2 * c ^ 2 / (e * (h / (2 * π))) ∧
    m_e ^ 2 * c ^ 2 / (e * (h / (2 * π))) < 4.42e9 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  obtain ⟨m1, m2⟩ := m_e_bar
  have hm := m_e_pos
  have hp0 : π ≠ 0 := Real.pi_pos.ne'
  have sq1 : (9.1093837111e-31 : ℝ) ^ 2 ≤ m_e ^ 2 := pow_le_pow_left₀ (by norm_num) m1 2
  have sq2 : m_e ^ 2 ≤ (9.1093837167e-31 : ℝ) ^ 2 := pow_le_pow_left₀ hm.le m2 2
  have key : m_e ^ 2 * c ^ 2 / (e * (h / (2 * π))) = 2 * c ^ 2 * (π * m_e ^ 2) / (e * h) := by
    unfold e h
    first | (field_simp; ring) | field_simp
  rw [key]
  have hd : (0 : ℝ) < e * h := by unfold e h; norm_num
  have a1 : (3.1415 : ℝ) * 9.1093837111e-31 ^ 2 ≤ π * m_e ^ 2 :=
    mul_le_mul p1.le sq1 (by norm_num) Real.pi_pos.le
  have a2 : π * m_e ^ 2 ≤ (3.1416 : ℝ) * 9.1093837167e-31 ^ 2 :=
    mul_le_mul p2.le sq2 (by positivity) (by norm_num)
  constructor
  · rw [lt_div_iff₀ hd]; unfold c e h; nlinarith
  · rw [div_lt_iff₀ hd]; unfold c e h; nlinarith

theorem flux_quanta_per_m2 : (4.8359e14 : ℝ) < 2 * e / h ∧ 2 * e / h < 4.8360e14 := by
  unfold e h; norm_num

theorem electron_gyroradius (me q E B v : ℝ) (hq : q ≠ 0) (hB : B ≠ 0) (hme : me ≠ 0)
    (hv : v ^ 2 = 2 * E / me) : (me * v / (q * B)) ^ 2 = 2 * me * E / (q * B) ^ 2 := by
  rw [div_pow, mul_pow, hv]
  first | (field_simp; ring) | field_simp

theorem electron_gyroradius_value :
    (106e-6 : ℝ) ^ 2 < 2 * m_e * (1000 * e) / (e * 1) ^ 2 ∧ 2 * m_e * (1000 * e) / (e * 1) ^ 2 < (107e-6 : ℝ) ^ 2 := by
  obtain ⟨m1, m2⟩ := m_e_bar
  have hd : (0 : ℝ) < (e * 1) ^ 2 := by unfold e; norm_num
  constructor
  · rw [lt_div_iff₀ hd]; unfold e; nlinarith
  · rw [div_lt_iff₀ hd]; unfold e; nlinarith

/-- Magnetic constant μ₀ (N/A²), measured since 2019. -/
axiom mu0 : ℝ
/-- CODATA 2022: 1.25663706127(20)·10⁻⁶ N/A². -/
axiom mu0_bar : (1.25663706107e-6 : ℝ) ≤ mu0 ∧ mu0 ≤ 1.25663706147e-6

theorem energy_density_1T : (397887 : ℝ) < 1 ^ 2 / (2 * mu0) ∧ 1 ^ 2 / (2 * mu0) < 397888 := by
  obtain ⟨a, b⟩ := mu0_bar
  have hp : 0 < 2 * mu0 := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem wire_field : (19.999e-6 : ℝ) < mu0 * 1 / (2 * π * 0.01) ∧ mu0 * 1 / (2 * π * 0.01) < 20.001e-6 := by
  obtain ⟨a, b⟩ := mu0_bar
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : 0 < 2 * π * 0.01 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

end WikiPhysics.TeslaUnit
