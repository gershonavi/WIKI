import WikiPhysics.Basic

/-!
# Galvanomagnetic effects (אפקטים גלוונו-מגנטיים)

No experimental axiom. The electron density of copper (8.47 × 10²⁸ m⁻³) and the electron mobility
of InSb (7.7 m²/(V s)) are input numbers.

Exact checks:
* Drude tensor inversion: with `σ_xx = σ₀/(1 + w²)` and `σ_xy = σ₀ w/(1 + w²)`,
  `ρ_xx = σ_xx/(σ_xx² + σ_xy²) = 1/σ₀` (no magnetoresistance for one carrier type) and
  `ρ_xy = σ_xy/(σ_xx² + σ_xy²) = w/σ₀`;
* with `w = μB` and `σ₀ = n e μ`, the Hall resistivity is `B/(n e)`, independent of μ;
* compensated two-band metal (`n₁ = n₂ = n`, mobilities `μ₁`, `m₂`):
  `σ₁σ₂(μ₁ + m₂)²B²/(σ₁ + σ₂)² = μ₁ m₂ B²` — magnetoresistance grows without saturation;
* Hall voltage `IB/(n e t)` in a copper foil (I = 1 A, B = 1 T, t = 0.1 mm): between
  0.736 and 0.738 µV;
* Corbino-disc geometric magnetoresistance `(μB)²` for InSb at 1 T: 59.29.
-/

namespace WikiPhysics.GalvanomagneticEffects

open WikiPhysics Real

theorem drude_inversion (σ₀ w : ℝ) (hσ : σ₀ ≠ 0) :
    (σ₀ / (1 + w ^ 2)) / ((σ₀ / (1 + w ^ 2)) ^ 2 + (σ₀ * w / (1 + w ^ 2)) ^ 2) = 1 / σ₀ ∧
      (σ₀ * w / (1 + w ^ 2)) / ((σ₀ / (1 + w ^ 2)) ^ 2 + (σ₀ * w / (1 + w ^ 2)) ^ 2) = w / σ₀ := by
  have h1 : (1 + w ^ 2) ≠ 0 := by positivity
  have hden : (σ₀ / (1 + w ^ 2)) ^ 2 + (σ₀ * w / (1 + w ^ 2)) ^ 2 = σ₀ ^ 2 / (1 + w ^ 2) := by
    field_simp <;> ring
  rw [hden]
  constructor
  · field_simp <;> ring
  · field_simp <;> ring

theorem hall_resistivity (n e' μ B : ℝ) (hn : n ≠ 0) (he : e' ≠ 0) (hμ : μ ≠ 0) :
    μ * B / (n * e' * μ) = B / (n * e') := by
  field_simp <;> ring

theorem compensated_mr (n e' μ₁ m₂ B : ℝ) (hn : 0 < n) (he : 0 < e') (h1 : 0 < μ₁) (h2 : 0 < m₂) :
    (n * e' * μ₁) * (n * e' * m₂) * (μ₁ + m₂) ^ 2 * B ^ 2 / (n * e' * μ₁ + n * e' * m₂) ^ 2 =
      μ₁ * m₂ * B ^ 2 := by
  have hs : n * e' * μ₁ + n * e' * m₂ = n * e' * (μ₁ + m₂) := by ring
  have hne : n * e' * (μ₁ + m₂) ≠ 0 := by positivity
  rw [hs]
  field_simp <;> ring

theorem copper_hall_voltage :
    0.736e-6 < 1 * 1 / (8.47e28 * e * 1e-4) ∧ 1 * 1 / (8.47e28 * e * 1e-4) < 0.738e-6 := by
  unfold e
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem corbino_insb : ((7.7 : ℝ) * 1) ^ 2 = 59.29 := by norm_num

end WikiPhysics.GalvanomagneticEffects
