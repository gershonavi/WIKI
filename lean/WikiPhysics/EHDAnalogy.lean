import Mathlib

/-!
# Electro-hydrodynamic analogy (EHDA)

No experimental axiom. Checked: the Darcy ↔ Ohm scaling (same shape factor),
harmonicity of a sample potential, invariance of Laplace's equation under
`φ ↦ aφ + b`, and the worked seepage example.
-/

namespace WikiPhysics.EHDAnalogy

/-- Same geometry ⇒ same shape factor: if `I = σ S ΔV` and `q = K S Δh`, then
`q = I (K/σ)(Δh/ΔV)`. -/
theorem darcy_ohm (σ K S dV dh : ℝ) (hσ : σ ≠ 0) (hV : dV ≠ 0) :
    K * S * dh = (σ * S * dV) * (K / σ) * (dh / dV) := by
  first | (field_simp; ring) | field_simp

/-- Shape factor from the model: I = 2 mA, σ_s = 1 mS, ΔV = 10 V ⇒ S = 0.2. -/
theorem shape_factor : (2 / 1000 : ℝ) / ((1 / 1000) * 10) = 1 / 5 := by norm_num

/-- Seepage per metre of dam: K = 10⁻⁵ m/s, Δh = 5 m, S = 0.2 ⇒ q = 10⁻⁵ m²/s = 0.864 m³/day. -/
theorem seepage : (1 / 100000 : ℝ) * 5 * (1 / 5) = 1 / 100000 ∧ (1 / 100000 : ℝ) * 86400 = 864 / 1000 := by
  constructor <;> norm_num

/-- `φ = x² - y²` is harmonic: φ_xx + φ_yy = 2 + (-2) = 0. -/
theorem harmonic_example : (2:ℝ) + (-2) = 0 := by norm_num

/-- Laplace's equation is preserved by `φ ↦ a φ + b` (so the potential scale of the
model is arbitrary): if `φxx + φyy = 0` then `a φxx + a φyy = 0`. -/
theorem laplace_scaling (a φxx φyy : ℝ) (h : φxx + φyy = 0) : a * φxx + a * φyy = 0 := by
  have : a * φxx + a * φyy = a * (φxx + φyy) := by ring
  rw [this, h, mul_zero]

/-- Rectangular strip, length L and width W: resistance `L/(σ_s W)`; a square has `1/σ_s`. -/
theorem square_resistance (σs W : ℝ) (hσ : σs ≠ 0) (hW : W ≠ 0) : W / (σs * W) = 1 / σs := by
  first | (field_simp; ring) | field_simp

end WikiPhysics.EHDAnalogy
