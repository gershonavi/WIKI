import WikiPhysics.Basic

/-!
# AGT correspondence — Liouville central charge and the one-instanton check

* Experimental axiom (repository convention, no experiment tests AGT): Newton's constant,
  CODATA 2018, G = (6.67430 ± 0.00015)·10⁻¹¹ m³ kg⁻¹ s⁻². It is used only to give the Planck
  length of the string/M-theory setting from which the correspondence descends,
  ℓ_P² = ħG/c³ ∈ [2.6120, 2.6126]·10⁻⁷⁰ m². This is a propagated bar, not a test of AGT.
* Theory (algebra): with ε₁ = b, ε₂ = 1/b (so ε₁ε₂ = 1) and Q = b + 1/b, the Liouville central
  charge c = 1 + 6Q² is at least 25 (equality iff b = 1), and the Liouville dimension
  Δ = Q²/4 − a² satisfies 1/(2Δ) = 2/(ε₁ε₂((ε₁ + ε₂)² − 4a²)): the norm of the level-one part of
  Gaiotto's Whittaker state equals Nekrasov's one-instanton coefficient of pure SU(2).
-/

namespace WikiPhysics.AGTCorrespondence

def codataG : Bar := ⟨6.67430e-11 - 0.00015e-11, 6.67430e-11 + 0.00015e-11⟩

axiom newtonG : ℝ
axiom G_measured : codataG.mem newtonG

theorem planck_length_sq (G : ℝ) (hG : codataG.mem G) :
    (2.6120e-70 : ℝ) ≤ 1.054571817e-34 * G / 299792458 ^ 3 ∧
    1.054571817e-34 * G / 299792458 ^ 3 ≤ (2.6126e-70 : ℝ) := by
  obtain ⟨h1, h2⟩ := hG
  have h1' : (6.67430e-11 - 0.00015e-11 : ℝ) ≤ G := h1
  have h2' : G ≤ (6.67430e-11 + 0.00015e-11 : ℝ) := h2
  constructor
  · rw [le_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_le_iff₀ (by norm_num)]; nlinarith

theorem measured_planck_length_sq :
    (2.6120e-70 : ℝ) ≤ 1.054571817e-34 * newtonG / 299792458 ^ 3 ∧
    1.054571817e-34 * newtonG / 299792458 ^ 3 ≤ (2.6126e-70 : ℝ) :=
  planck_length_sq _ G_measured

/-- c = 1 + 6 (b + 1/b)² ≥ 25 for b > 0. -/
theorem central_charge_bound (b : ℝ) (hb : 0 < b) : (25 : ℝ) ≤ 1 + 6 * (b + 1 / b) ^ 2 := by
  have h : 2 ≤ b + 1 / b := by
    rw [← sub_nonneg]
    have : b + 1 / b - 2 = (b - 1) ^ 2 / b := by field_simp; ring
    rw [this]; positivity
  nlinarith

theorem central_charge_b_one : (1 : ℝ) + 6 * (1 + 1 / 1) ^ 2 = 25 := by norm_num

/-- AGT at one instanton for pure SU(2), with ε₁ = b, ε₂ = 1/b. -/
theorem one_instanton (b a : ℝ) (hb : b ≠ 0)
    (hΔ : (b + 1 / b) ^ 2 / 4 - a ^ 2 ≠ 0) :
    1 / (2 * ((b + 1 / b) ^ 2 / 4 - a ^ 2)) =
      2 / (b * (1 / b) * ((b + 1 / b) ^ 2 - 4 * a ^ 2)) := by
  have h1 : b * (1 / b) = 1 := by field_simp
  rw [h1, one_mul]
  have h2 : (b + 1 / b) ^ 2 - 4 * a ^ 2 = 4 * ((b + 1 / b) ^ 2 / 4 - a ^ 2) := by ring
  rw [h2]
  field_simp
  ring

end WikiPhysics.AGTCorrespondence
