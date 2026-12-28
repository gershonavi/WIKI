import WikiPhysics.Basic

/-!
# X-rays — קרני רנטגן

**Experimental axiom** (published expanded uncertainty, k = 2): the Cu Kα₁ energy, 8047.817(8) eV
(High-precision measurement of the x-ray Cu Kα spectrum, NIST 2017, PMC5531297).
* `cu_wavelength`: E = hc/λ with the exact SI constants gives λ between 1.54059 and 1.54060 Å.
* `moseley_outside_error_bar`: the one-electron formula ¾·13.605693·28² eV is far outside the bar (it is a 0.6 % approximation);
  `moseley_close`: the deviation is less than 0.7 %.

Theory and arithmetic: `duane_hunt` (hc/(e·100 kV) = 0.12398 Å), `compton`: the shift formula derived from energy and momentum
conservation; `compton_wavelength` (h/mc, with the CODATA electron mass from `Basic`), `backscatter`; `layers`: attenuation multiplies over layers;
`lead_exponent`, `shadow_exponents`: the exponents of the shadow examples; `ct_example`: the four-cell reconstruction is the unique solution.

**Not checked:** the attenuation coefficients (NIST tables, quoted without a bar), the doses, the efficiency of the tube.
-/

namespace WikiPhysics.XRaysMain

noncomputable section

axiom E_CuKa1 : ℝ
/-- eV; published expanded uncertainty (k = 2) -/
axiom E_CuKa1_bar : (pm 8047.817 0.008).mem E_CuKa1

/-- wavelength in Å of a photon of energy E in eV -/
def wavelength (E : ℝ) : ℝ := h * c / (E * e) * 1e10

theorem cu_wavelength : (1.54059 : ℝ) < wavelength E_CuKa1 ∧ wavelength E_CuKa1 < (1.5406 : ℝ) := by
  obtain ⟨a, b⟩ := E_CuKa1_bar
  have a' : (8047.809 : ℝ) ≤ E_CuKa1 := le_trans (by norm_num) a
  have b' : E_CuKa1 ≤ (8047.825 : ℝ) := le_trans b (by norm_num)
  have hE : 0 < E_CuKa1 := by linarith
  have he : (0 : ℝ) < e := by unfold e; norm_num
  have hp : 0 < E_CuKa1 * e := mul_pos hE he
  have key : wavelength E_CuKa1 = h * c * 1e10 / (E_CuKa1 * e) := by unfold wavelength; ring
  rw [key]
  constructor
  · rw [lt_div_iff₀ hp]; unfold h c e; nlinarith
  · rw [div_lt_iff₀ hp]; unfold h c e; nlinarith

def moseley (Z : ℝ) : ℝ := 3 / 4 * 13.605693 * (Z - 1) ^ 2

theorem moseley_outside_error_bar : ¬ (pm 8047.817 0.008).mem (moseley 29) := by
  rintro ⟨a, _⟩
  have a' : (8047.809 : ℝ) ≤ moseley 29 := le_trans (by norm_num) a
  unfold moseley at a'
  norm_num at a'

theorem moseley_close : 0.993 * E_CuKa1 < moseley 29 ∧ moseley 29 < E_CuKa1 := by
  obtain ⟨a, b⟩ := E_CuKa1_bar
  have a' : (8047.809 : ℝ) ≤ E_CuKa1 := le_trans (by norm_num) a
  have b' : E_CuKa1 ≤ (8047.825 : ℝ) := le_trans b (by norm_num)
  have hm : moseley 29 = 8000.147484 := by unfold moseley; norm_num
  rw [hm]; constructor <;> linarith

theorem duane_hunt : (0.12398 : ℝ) < wavelength 100000 ∧ wavelength 100000 < (0.12399 : ℝ) := by
  unfold wavelength h c e; constructor <;> norm_num

/-- Momentum: P² = p² + q² − 2pq·C; energy (divided by c): p + M = q + W with W² = P² + M², M = mc. -/
theorem compton (p q M C W P2 : ℝ) (hp : p ≠ 0) (hq : q ≠ 0) (hM : M ≠ 0) (momentum : P2 = p ^ 2 + q ^ 2 - 2 * p * q * C)
    (energy : p + M = q + W) (shell : W ^ 2 = P2 + M ^ 2) (k : ℝ) : k / q - k / p = k / M * (1 - C) := by
  have hW : W = p - q + M := by linarith
  have key : M * (p - q) = p * q * (1 - C) := by
    rw [hW, momentum] at shell
    linear_combination shell / 2
  field_simp
  linear_combination k * key

theorem compton_wavelength : (0.024263 : ℝ) < h / (m_e * c) * 1e10 ∧ h / (m_e * c) * 1e10 < (0.024264 : ℝ) := by
  obtain ⟨a, b⟩ := m_e_bar
  have hp : 0 < m_e * c := mul_pos m_e_pos (by unfold c; norm_num)
  have key : h / (m_e * c) * 1e10 = h * 1e10 / (m_e * c) := by ring
  rw [key]
  constructor
  · rw [lt_div_iff₀ hp]; unfold h c; nlinarith
  · rw [div_lt_iff₀ hp]; unfold h c; nlinarith

theorem backscatter : (71.8 : ℝ) < 100 / (1 + 2 * 100 / 511) ∧ 100 / (1 + 2 * 100 / 511) < (71.9 : ℝ) := by
  constructor <;> norm_num

theorem layers (I m1 x1 m2 x2 : ℝ) :
    I * Real.exp (-(m1 * x1)) * Real.exp (-(m2 * x2)) = I * Real.exp (-(m1 * x1 + m2 * x2)) := by
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- −dI/dx = μ I for I = I₀ e^{−μx} -/
theorem attenuation_law (I0 mu x : ℝ) : HasDerivAt (fun y => I0 * Real.exp (-(mu * y))) (-(mu * (I0 * Real.exp (-(mu * x))))) x := by
  have h1 : HasDerivAt (fun y : ℝ => -(mu * y)) (-mu) x := by
    simpa using ((hasDerivAt_id' x).const_mul mu).neg
  have h2 := (h1.exp).const_mul I0
  convert h2 using 1
  ring

theorem lead_exponent : |5.549 * 11.35 * 0.05 - (3.15 : ℝ)| < 0.002 := by
  rw [abs_lt]; constructor <;> norm_num

theorem shadow_exponents : |0.2048 * 1.06 * 4 - (0.8684 : ℝ)| < 0.0001 ∧
    |0.2048 * 1.06 * 3 + 0.3148 * 1.92 - (1.2557 : ℝ)| < 0.0001 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

theorem ct_example (a b d f : ℝ) (h1 : a + b = 5) (h2 : d + f = 9) (h3 : a + d = 7) (h4 : a + f = 4) :
    a = 1 ∧ b = 4 ∧ d = 6 ∧ f = 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem bragg_nacl : |1.5406 / (2 * 2.820) - (0.2732 : ℝ)| < 0.0001 := by
  rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.XRaysMain
