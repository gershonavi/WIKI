import WikiPhysics.Basic

/-!
# Angle-resolved photoemission — the momentum conversion constant and worked kinematics

* Experimental axiom: electron mass, CODATA 2022, m_e = 9.1093837139(28) × 10⁻³¹ kg.
* Propagated bar: the ARPES conversion constant √(2 m_e · 1 eV)/ħ (e and ħ exact in SI) lies in
  [5.1231, 5.1233] × 10⁹ m⁻¹, i.e. k_∥ = 0.5123 Å⁻¹ · √(E_k/eV) · sin θ. Propagation only: this
  does not test photoemission theory.
* Worked kinematics (arithmetic): energy bookkeeping E_k = hν − W − E_B with He I light; the
  Fermi wave vector of a parabolic surface state; the self-energy width of a linear band;
  the mass enhancement 1 + λ.
-/

namespace WikiPhysics.ARPES

def codataMe : Bar := ⟨9.1093837139e-31 - 0.0000000028e-31, 9.1093837139e-31 + 0.0000000028e-31⟩

axiom me : ℝ
axiom me_measured : codataMe.mem me

def eCharge : ℝ := 1.602176634e-19
def hbar : ℝ := 1.054571817e-34

/-- (√(2 m_e e)/ħ)² ∈ [(5.1231e9)², (5.1233e9)²]. -/
theorem conversion_constant_sq (m : ℝ) (hm : codataMe.mem m) :
    (5.1231e9 : ℝ)^2 ≤ 2 * m * eCharge / hbar^2 ∧ 2 * m * eCharge / hbar^2 ≤ (5.1233e9 : ℝ)^2 := by
  obtain ⟨h1, h2⟩ := hm
  have h1' : (9.1093837139e-31 - 0.0000000028e-31 : ℝ) ≤ m := h1
  have h2' : m ≤ (9.1093837139e-31 + 0.0000000028e-31 : ℝ) := h2
  unfold eCharge hbar
  have hpos : (0 : ℝ) < (1.054571817e-34)^2 := by norm_num
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith

/-- He I photons (21.22 eV), Fermi edge at 16.64 eV kinetic energy: the (analyser) work
function is 4.58 eV; a state 0.40 eV below E_F appears at 16.24 eV. -/
theorem energy_bookkeeping : (21.22 : ℝ) - 16.64 = 4.58 ∧ (21.22 : ℝ) - 4.58 - 0.40 = 16.24 := by
  norm_num

/-- Parabolic surface state E = −E₀ + ħ²k²/2m*: k_F² = 2m*E₀/ħ²; in Å⁻¹ with the constant 0.5123:
k_F² = 0.5123² · 0.46 · 0.40 ∈ [0.0482, 0.0484] (k_F ≈ 0.220 Å⁻¹). -/
theorem cu111_kF_sq : (0.0482 : ℝ) ≤ 0.5123^2 * 0.46 * 0.40 ∧ 0.5123^2 * 0.46 * 0.40 ≤ (0.0484 : ℝ) := by
  constructor <;> norm_num

/-- Emission angle at the Fermi level: sin θ = k_F / (0.5123 √16.64); sin²θ = 0.46·0.40/16.64
∈ [0.01105, 0.01106] (θ ≈ 6.0°). -/
theorem cu111_angle_sq : (0.01105 : ℝ) ≤ 0.46 * 0.40 / 16.64 ∧ 0.46 * 0.40 / 16.64 ≤ (0.01106 : ℝ) := by
  constructor <;> norm_num

/-- For a linear bare band E₀(k) = v k, the MDC half-width formula gives Σ'' = v w / 2. -/
theorem sigma2_linear (v k w : ℝ) : (1/2) * (v * (k + w/2) - v * (k - w/2)) = v * w / 2 := by ring

/-- Mass enhancement: if E − Σ'(E) = v k with Σ'(E) = −λ E near E_F, then E = v k/(1 + λ). -/
theorem mass_enhancement (lam v k E : ℝ) (hl : 1 + lam ≠ 0) (h : E - (-lam * E) = v * k) :
    E = v * k / (1 + lam) := by
  field_simp; linarith

end WikiPhysics.ARPES
