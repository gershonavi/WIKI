import WikiPhysics.Basic

/-!
# Alternative stress measures — uniaxial stretch of an incompressible solid

* Experimental axiom: Earth's gravitational parameter (IERS), GM = 3.986004418·10¹⁴ ± 8·10⁵ m³ s⁻²,
  used for the weight of a test mass: a 10 kg mass on a strip of initial cross-section 1 cm²
  gives a nominal (engineering, first Piola–Kirchhoff) stress P = m·GM/R²/A₀ ∈ [982.02, 982.03] kPa.
  Propagation of the axiom's bar only.
* Theory (algebra), uniaxial stretch λ with lateral stretches λ₂ = λ₃, λ₂² = 1/λ (incompressible, J = 1):
  σ = λ P (Cauchy), S = P/λ (second Piola–Kirchhoff), and power conjugacy P·λ̇ = S·Ė with
  E = (λ² − 1)/2, Ė = λ λ̇.
* Neo-Hookean numbers: μ = 0.4 MPa, λ = 2 gives P = μ(λ − λ⁻²) = 0.7 MPa, σ = 1.4 MPa, S = 0.35 MPa.
-/

namespace WikiPhysics.StressMeasures

def iersGM : Bar := ⟨3.986004418e14 - 8e5, 3.986004418e14 + 8e5⟩

axiom earthGM : ℝ
axiom GM_measured : iersGM.mem earthGM

theorem nominal_stress :
    (982.02e3 : ℝ) ≤ 10 * (earthGM / 6371e3 ^ 2) / 1e-4 ∧
    10 * (earthGM / 6371e3 ^ 2) / 1e-4 ≤ (982.03e3 : ℝ) := by
  obtain ⟨h1, h2⟩ := GM_measured
  have h1' : (3.986004418e14 - 8e5 : ℝ) ≤ earthGM := h1
  have h2' : earthGM ≤ (3.986004418e14 + 8e5 : ℝ) := h2
  constructor
  · rw [le_div_iff₀ (by norm_num)]
    have : (9.8202 : ℝ) ≤ earthGM / 6371e3 ^ 2 := by rw [le_div_iff₀ (by norm_num)]; linarith
    linarith
  · rw [div_le_iff₀ (by norm_num)]
    have : earthGM / 6371e3 ^ 2 ≤ (9.8203 : ℝ) := by rw [div_le_iff₀ (by norm_num)]; linarith
    linarith

/-- Incompressibility: J = λ λ₂² = 1 when λ₂² = 1/λ. -/
theorem incompressible (lam l2sq : ℝ) (hl : lam ≠ 0) (h : l2sq = 1 / lam) : lam * l2sq = 1 := by
  rw [h]; field_simp

/-- P = J σ F⁻ᵀ in the stretch direction: P = σ / λ when J = 1, so σ = λ P. -/
theorem cauchy_from_nominal (σ lam : ℝ) (hl : lam ≠ 0) : lam * (1 * σ / lam) = σ := by
  field_simp

/-- Power conjugacy: P λ̇ = S Ė with S = P/λ and Ė = λ λ̇. -/
theorem power_conjugacy (P lam lamdot : ℝ) (hl : lam ≠ 0) :
    P * lamdot = (P / lam) * (lam * lamdot) := by
  field_simp

theorem neo_hookean_example :
    (0.4 : ℝ) * (2 - 1 / 2 ^ 2) = 0.7 ∧ (2 : ℝ) * 0.7 = 1.4 ∧ (0.7 : ℝ) / 2 = 0.35 := by
  norm_num

end WikiPhysics.StressMeasures
