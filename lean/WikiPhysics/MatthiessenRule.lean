import WikiPhysics.Basic

/-!
# Matthiessen's rule (כלל מתיסן)

No experimental axiom. Copper's room-temperature resistivity 1.68 × 10⁻⁸ Ω m, the electron
density 8.47 × 10²⁸ m⁻³ and the relaxation times are input numbers.

Exact checks:
* Drude with independent scattering mechanisms: `1/τ = 1/τ₁ + 1/τ₂` gives
  `ρ = m/(n e² τ) = m/(n e² τ₁) + m/(n e² τ₂)` — the rule `ρ = ρ₁ + ρ₂`;
* residual resistance ratio: `RRR = (ρ₀ + ρ_ph)/ρ₀`; with `ρ₀ = ρ_ph/1000` it equals 1001;
* the rule is equivalent to `dρ/dT` being independent of ρ₀ (the curves are rigidly shifted);
* Nordheim's rule `ρ₀ ∝ x(1 − x)` is symmetric and maximal at `x = 1/2`;
* Drude relaxation time of copper at room temperature, `τ = m/(n e² ρ)`, between 2.49 × 10⁻¹⁴
  and 2.50 × 10⁻¹⁴ s (uses the CODATA `m_e` bar).
-/

namespace WikiPhysics.MatthiessenRule

open WikiPhysics Real

theorem matthiessen (m n e' τ1 τ2 : ℝ) (hn : n ≠ 0) (he : e' ≠ 0) (h1 : τ1 ≠ 0) (h2 : τ2 ≠ 0) :
    m / (n * e' ^ 2) * (1 / τ1 + 1 / τ2) = m / (n * e' ^ 2 * τ1) + m / (n * e' ^ 2 * τ2) := by
  field_simp <;> ring

theorem rrr (ρph : ℝ) (h : ρph ≠ 0) : (ρph / 1000 + ρph) / (ρph / 1000) = 1001 := by
  field_simp <;> ring

theorem rigid_shift (ρ0 : ℝ) (f : ℝ → ℝ) (T f' : ℝ) (hf : HasDerivAt f f' T) :
    HasDerivAt (fun t => ρ0 + f t) f' T := by
  simpa using hf.const_add ρ0

theorem nordheim (x : ℝ) : x * (1 - x) = (1 - x) * (1 - (1 - x)) ∧ x * (1 - x) ≤ 1 / 4 := by
  constructor
  · ring
  · nlinarith [sq_nonneg (x - 1 / 2)]

theorem copper_tau :
    2.49e-14 < m_e / (8.47e28 * e ^ 2 * 1.68e-8) ∧ m_e / (8.47e28 * e ^ 2 * 1.68e-8) < 2.50e-14 := by
  obtain ⟨m1, m2⟩ := m_e_bar
  unfold e
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

end WikiPhysics.MatthiessenRule
