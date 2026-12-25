import Mathlib

/-!
# Diffusion in a plasma

No experimental axiom: model relations and the article's worked numbers.
-/

namespace WikiPhysics.PlasmaDiffusion

/-- Cross-field diffusion `D⊥ = D / (1 + (ω_c τ)²)` never exceeds `D`. -/
theorem perp_le (D x : ℝ) (hD : 0 ≤ D) : D / (1 + x ^ 2) ≤ D := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg x]

/-- Strong field limit: with `D = v² τ` and Larmor radius `r = v/ω`,
`D / (ω τ)² = r² / τ` (random walk with step r_L every collision time). -/
theorem strong_field (v τ ω : ℝ) (hτ : τ ≠ 0) (hω : ω ≠ 0) :
    v ^ 2 * τ / (ω * τ) ^ 2 = (v / ω) ^ 2 / τ := by
  first | (field_simp; ring) | field_simp

/-- Ambipolar diffusion with Einstein relations `D = μ T` (T in volts):
`D_a = (μi De + μe Di)/(μi + μe) = μi μe (Te + Ti)/(μi + μe)`. -/
theorem ambipolar (μi μe Ti Te : ℝ) (h : μi + μe ≠ 0) :
    (μi * (μe * Te) + μe * (μi * Ti)) / (μi + μe) = μi * μe * (Te + Ti) / (μi + μe) := by
  congr 1; ring

/-- ... and it is at most `Di (1 + Te/Ti) = μi (Te + Ti)`. -/
theorem ambipolar_le (μi μe Ti Te : ℝ) (hi : 0 < μi) (he : 0 < μe) (hT : 0 ≤ Te + Ti) :
    μi * μe * (Te + Ti) / (μi + μe) ≤ μi * (Te + Ti) := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg (mul_nonneg hi.le hi.le) hT]

/-- Bohm coefficient `T/(16 B)` for T = 10 eV, B = 1 T: 0.625 m²/s. -/
theorem bohm_example : (10:ℝ) / (16 * 1) = 5 / 8 := by norm_num

/-- √1000 ∈ (31.62, 31.63), used for T^{3/2} at 10 eV. -/
theorem sqrt1000 : (31.62:ℝ) < Real.sqrt 1000 ∧ Real.sqrt 1000 < 31.63 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Spitzer resistivity `5.2e-5 · 10 / 10^{3/2}` (ln Λ = 10, T = 10 eV) lies in
(1.64, 1.65) × 10⁻⁵ Ω·m. -/
theorem spitzer_example : (1.64e-5:ℝ) < 5.2e-4 / Real.sqrt 1000 ∧
    5.2e-4 / Real.sqrt 1000 < 1.65e-5 := by
  obtain ⟨h1, h2⟩ := sqrt1000
  have hp : 0 < Real.sqrt 1000 := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

end WikiPhysics.PlasmaDiffusion
