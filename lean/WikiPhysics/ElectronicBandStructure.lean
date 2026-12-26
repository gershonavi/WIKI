import WikiPhysics.Basic

/-!
# Electronic band structure — מבנה פסים אלקטרוני

Exact checks of the derivations in the article:
* `tb_velocity`: for the 1D tight-binding band `E(k) = −2t cos(ka)`, `dE/dk = 2ta sin(ka)`;
* `tb_curvature`: `d²E/dk² = 2ta² cos(ka)`, which at `k = 0` is `2ta²`, so `m* = ħ²/(2ta²)`;
* `tb_width`: the band runs from `−2t` (k = 0) to `+2t` (k = π/a): width `4t`;
* `nfe_gap`: the 2×2 matrix `(ε V; V ε)` has eigenvalues `ε ± V` (checked through the
  characteristic polynomial), so the gap at the zone boundary is `2|V|`;
* numbers: `effective_mass` (t = 1 eV, a = 0.3 nm: m*/m_e ∈ (0.42, 0.43), CODATA bar on m_e),
  `graphene_velocity` (`3ta/(2ħ)` for t = 2.8 eV, a = 0.142 nm ∈ (9.0, 9.1)·10⁵ m/s),
  `level_spacing` (4 eV spread over 10²² levels: 4·10⁻²² eV).

**No experimental axiom.** The hopping energies and lattice constants are typical model inputs.
-/

namespace WikiPhysics.ElectronicBandStructure

open Real

theorem tb_velocity (t a k : ℝ) :
    HasDerivAt (fun q => -2 * t * Real.cos (q * a)) (2 * t * a * Real.sin (k * a)) k := by
  have h := ((Real.hasDerivAt_cos (k * a)).comp k ((hasDerivAt_id' k).mul_const a)).const_mul (-2 * t)
  convert h using 1
  ring

theorem tb_curvature (t a k : ℝ) :
    HasDerivAt (fun q => 2 * t * a * Real.sin (q * a)) (2 * t * a ^ 2 * Real.cos (k * a)) k := by
  have h := ((Real.hasDerivAt_sin (k * a)).comp k ((hasDerivAt_id' k).mul_const a)).const_mul (2 * t * a)
  convert h using 1
  ring

theorem tb_width (t : ℝ) : (-2 * t * Real.cos (Real.pi)) - (-2 * t * Real.cos 0) = 4 * t := by
  rw [Real.cos_pi, Real.cos_zero]; ring

theorem nfe_gap (ε V x : ℝ) : (ε - x) * (ε - x) - V * V = (x - (ε + V)) * (x - (ε - V)) := by ring

theorem effective_mass :
    (0.42 : ℝ) < (h / (2 * π)) ^ 2 / (2 * e * (3e-10) ^ 2) / m_e ∧
    (h / (2 * π)) ^ 2 / (2 * e * (3e-10) ^ 2) / m_e < 0.43 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  obtain ⟨m1, m2⟩ := m_e_bar
  have hm := m_e_pos
  have hm0 : m_e ≠ 0 := hm.ne'
  have hp0 : π ≠ 0 := Real.pi_pos.ne'
  have e1 : (h / (2 * π)) ^ 2 / (2 * e * (3e-10) ^ 2) / m_e = h ^ 2 / (8 * e * (3e-10) ^ 2) / (π ^ 2 * m_e) := by
    unfold h e
    first | (field_simp; ring) | field_simp
  rw [e1]
  have s1 : (3.1415 : ℝ) ^ 2 ≤ π ^ 2 := pow_le_pow_left₀ (by norm_num) p1.le 2
  have s2 : π ^ 2 ≤ (3.1416 : ℝ) ^ 2 := pow_le_pow_left₀ Real.pi_pos.le p2.le 2
  have a1 : (3.1415 : ℝ) ^ 2 * 9.1093837111e-31 ≤ π ^ 2 * m_e := mul_le_mul s1 m1 (by norm_num) (by positivity)
  have a2 : π ^ 2 * m_e ≤ (3.1416 : ℝ) ^ 2 * 9.1093837167e-31 := mul_le_mul s2 m2 hm.le (by norm_num)
  have hd : 0 < π ^ 2 * m_e := by positivity
  constructor
  · rw [lt_div_iff₀ hd]; unfold h e; nlinarith
  · rw [div_lt_iff₀ hd]; unfold h e; nlinarith

theorem graphene_velocity : (9.0e5 : ℝ) < 3 * (2.8 * e) * 1.42e-10 / (2 * (h / (2 * π))) ∧
    3 * (2.8 * e) * 1.42e-10 / (2 * (h / (2 * π))) < 9.1e5 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp0 : π ≠ 0 := Real.pi_pos.ne'
  have e1 : 3 * (2.8 * e) * 1.42e-10 / (2 * (h / (2 * π))) = (3 * (2.8 * e) * 1.42e-10 / h) * π := by
    unfold h e
    first | (field_simp; ring) | field_simp
  rw [e1]
  have k : (2.88e5 : ℝ) < 3 * (2.8 * e) * 1.42e-10 / h ∧ 3 * (2.8 * e) * 1.42e-10 / h < 2.89e5 := by
    unfold e h; norm_num
  obtain ⟨k1, k2⟩ := k
  constructor <;> nlinarith

theorem level_spacing : (4 : ℝ) / 1e22 = 4e-22 := by norm_num

end WikiPhysics.ElectronicBandStructure
