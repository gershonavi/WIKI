import WikiPhysics.Basic

/-!
# Piezoelectricity — פיזואלקטריות

Exact checks of the derivations in the article:
* `centrosymmetric_no_piezo`: if inversion maps the coefficient `d` to `−d` (polarization odd,
  stress even) and the crystal is invariant, `d = −d`, then `d = 0`;
* `constitutive_from_gibbs`: from `G(T, E) = −½ s T² − d T E − ½ ε E²`, the strain
  `S = −∂G/∂T = sT + dE` and the displacement `D = −∂G/∂E = dT + εE` contain the same `d`
  (Maxwell relation), stated as two `HasDerivAt` facts;
* `clamped_compliance`: `s − d²/ε = s (1 − k²)` with `k² = d²/(sε)`;
* numbers: `quartz_cube_voltage` (d = 2.3 pC/N, F = 2 kN, ε_r = 4.5, 1 cm cube: V ∈ (11.5, 11.6) kV),
  `pzt_coupling` (PZT-5A datasheet-type inputs d₃₃ = 374 pC/N, s₃₃ = 18.8·10⁻¹² m²/N,
  ε₃₃ = 1700 ε₀: k₃₃² ∈ (0.49, 0.50)), `stack_stroke` (100 layers × 500 pm/V × 150 V = 7.5 µm),
  `watch_crystal` (2¹⁵ = 32768), `lbf` (2000 N ≈ 449.6 lbf, not 500).
  ε₀ = 8.8541878188·10⁻¹² F/m is used as a fixed input (CODATA 2022 central value).

**Experimental axiom (our bar).** The piezoelectric coefficient of α-quartz,
`d11 ∈ [2.2, 2.4]` pC/N (our bar around the usual 2.3). `quartz_voltage_range`: the open-circuit
voltage of the 1 cm cube under 2 kN then lies in (11.0, 12.1) kV.
-/

namespace WikiPhysics.Piezoelectricity

theorem centrosymmetric_no_piezo (d : ℝ) (h : d = -d) : d = 0 := by linarith

theorem constitutive_from_gibbs (s d ε T E : ℝ) :
    HasDerivAt (fun T' => -(-(1 / 2) * s * T' ^ 2 - d * T' * E - (1 / 2) * ε * E ^ 2)) (s * T + d * E) T ∧
    HasDerivAt (fun E' => -(-(1 / 2) * s * T ^ 2 - d * T * E' - (1 / 2) * ε * E' ^ 2)) (d * T + ε * E) E := by
  constructor
  · have h1 := ((hasDerivAt_pow 2 T).const_mul (-(1 / 2) * s))
    have h2 := ((hasDerivAt_id' T).const_mul d).mul_const E
    have h := ((h1.sub h2).sub_const ((1 / 2) * ε * E ^ 2)).neg
    convert h using 1 <;> first | ring | (norm_num; ring) | norm_num | (funext x; ring)
  · have h1 := ((hasDerivAt_id' E).const_mul (d * T))
    have h2 := ((hasDerivAt_pow 2 E).const_mul ((1 / 2) * ε))
    have h := ((h1.const_sub (-(1 / 2) * s * T ^ 2)).sub h2).neg
    convert h using 1 <;> first | ring | (norm_num; ring) | norm_num | (funext x; ring)

theorem clamped_compliance (s d ε : ℝ) (hs : s ≠ 0) (he : ε ≠ 0) :
    s - d ^ 2 / ε = s * (1 - d ^ 2 / (s * ε)) := by
  first | (field_simp; ring) | field_simp

def eps0 : ℝ := 8.8541878188e-12

theorem quartz_cube_voltage :
    (11.5e3 : ℝ) < 2.3e-12 * 2000 / (4.5 * eps0 * 1e-4 / 0.01) ∧
    2.3e-12 * 2000 / (4.5 * eps0 * 1e-4 / 0.01) < 11.6e3 := by
  unfold eps0; norm_num

theorem pzt_coupling : (0.49 : ℝ) < (374e-12) ^ 2 / (18.8e-12 * (1700 * eps0)) ∧
    (374e-12 : ℝ) ^ 2 / (18.8e-12 * (1700 * eps0)) < 0.50 := by
  unfold eps0; norm_num

theorem stack_stroke : (100 : ℝ) * (500e-12 * 150) = 7.5e-6 := by norm_num

theorem watch_crystal : (2 : ℕ) ^ 15 = 32768 := by norm_num

theorem lbf : (449 : ℝ) < 2000 / 4.4482216152605 ∧ 2000 / 4.4482216152605 < (450 : ℝ) := by norm_num

/-- Piezoelectric coefficient d₁₁ of α-quartz (C/N). -/
axiom d11 : ℝ
/-- Our bar around 2.3 pC/N. -/
axiom d11_bar : (2.2e-12 : ℝ) ≤ d11 ∧ d11 ≤ 2.4e-12

theorem quartz_voltage_range :
    (11.0e3 : ℝ) < d11 * 2000 / (4.5 * eps0 * 1e-4 / 0.01) ∧
    d11 * 2000 / (4.5 * eps0 * 1e-4 / 0.01) < 12.1e3 := by
  obtain ⟨a, b⟩ := d11_bar
  have hC : (0 : ℝ) < 4.5 * eps0 * 1e-4 / 0.01 := by unfold eps0; norm_num
  constructor
  · rw [lt_div_iff₀ hC]; unfold eps0; nlinarith
  · rw [div_lt_iff₀ hC]; unfold eps0; nlinarith

end WikiPhysics.Piezoelectricity
