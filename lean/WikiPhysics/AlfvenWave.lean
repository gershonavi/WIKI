import WikiPhysics.Basic

/-!
# Alfvén wave — vacuum permeability, Alfvén speeds

* Experimental axiom: since the 2019 SI redefinition μ₀ is measured (via the fine-structure
  constant): CODATA 2018, μ₀ = 1.256 637 062 12(19)·10⁻⁶ N A⁻².
* Excluded: the pre-2019 exact value 4π·10⁻⁷ = 1.256 637 061 44·10⁻⁶ lies outside the CODATA bar
  (by about 3.6 standard uncertainties) — μ₀ is no longer exactly 4π·10⁻⁷.
* Propagated bar: the solar-wind Alfvén speed at 1 AU (B = 5 nT, n = 5 cm⁻³ protons,
  m_p = 1.67262192·10⁻²⁷ kg) satisfies v_A² = B²/(μ₀ρ) ∈ [2.3788, 2.3789]·10⁹ m² s⁻²,
  i.e. v_A ≈ 48.8 km/s. Propagation of the axiom's bar, not a test of MHD.
* Theory (algebra): the relativistic correction v = v_A/√(1 + v_A²/c²) is below both v_A and c.
-/

namespace WikiPhysics.AlfvenWave

def codataMu0 : Bar := ⟨1.25663706212e-6 - 0.00000000019e-6, 1.25663706212e-6 + 0.00000000019e-6⟩

axiom mu0 : ℝ
axiom mu0_measured : codataMu0.mem mu0

theorem four_pi_excluded : ¬ codataMu0.mem (4 * Real.pi * 1e-7) := by
  rintro ⟨h, _⟩
  have h' : (1.25663706212e-6 - 0.00000000019e-6 : ℝ) ≤ 4 * Real.pi * 1e-7 := h
  have := Real.pi_lt_d20
  norm_num at h'
  linarith

theorem solar_wind_vA_sq (m : ℝ) (hm : codataMu0.mem m) :
    (2.3788e9 : ℝ) ≤ (5e-9) ^ 2 / (m * (5e6 * 1.67262192e-27)) ∧
    (5e-9 : ℝ) ^ 2 / (m * (5e6 * 1.67262192e-27)) ≤ (2.3789e9 : ℝ) := by
  obtain ⟨h1, h2⟩ := hm
  have h1' : (1.25663706212e-6 - 0.00000000019e-6 : ℝ) ≤ m := h1
  have h2' : m ≤ (1.25663706212e-6 + 0.00000000019e-6 : ℝ) := h2
  have hpos : (0 : ℝ) < m * (5e6 * 1.67262192e-27) := by nlinarith
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith

theorem solar_wind_vA : (48.77e3 : ℝ) ^ 2 ≤ 2.3788e9 ∧ (2.3789e9 : ℝ) ≤ 48.78e3 ^ 2 := by
  constructor <;> norm_num

theorem relativistic_slower (vA c : ℝ) (hv : 0 < vA) (hc : 0 < c) :
    vA / Real.sqrt (1 + vA ^ 2 / c ^ 2) < vA := by
  have h1 : 1 < 1 + vA ^ 2 / c ^ 2 := by
    have : 0 < vA ^ 2 / c ^ 2 := by positivity
    linarith
  have h2 : 1 < Real.sqrt (1 + vA ^ 2 / c ^ 2) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt (by norm_num) h1
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

end WikiPhysics.AlfvenWave
