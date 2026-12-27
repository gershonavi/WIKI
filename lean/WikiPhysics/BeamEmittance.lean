import WikiPhysics.Basic

/-!
# Beam emittance (אמיטנס)

Checks of the derivations and worked numbers in the article.

No experimental axiom: the article's numbers are design values (LHC β*, normalised emittance),
illustrative lattice parameters and a constructed four-particle example; none is a measured value
that the theory predicts independently, so nothing is axiomatised.

* `cs_invariant`: for x = √(εβ) cos ψ, x' = −√(ε/β) sin ψ (α = 0) the Courant–Snyder form
  x²/β + β x'² equals ε for every phase ψ.
* `drift_preserves`, `lens_preserves`: the determinant σ₁₁σ₂₂ − σ₁₂² of the beam matrix is
  unchanged by a drift (x ↦ x + L x') and by a thin lens (x' ↦ x' − k x).
* `four_particles`: the article's four particles have ⟨x²⟩ = ⟨x'²⟩ = 0.625, ⟨x x'⟩ = 0 before the
  1 m drift and ⟨x²⟩ = 1.25, ⟨x'²⟩ = 0.625, ⟨x x'⟩ = 0.625 after it; both give ε² = 0.390625.
* `quad_scan`: with σ₁₁ = 1, σ₁₂ = 0, σ₂₂ = 1/4 and L = 2 the screen size is (1 − 2k)² + 1,
  minimal (= L²σ₂₂ = 1) at k = 1/2; the recovered emittance is √(1 · 1/4) = 1/2.
* `waist_sizes`: σ = √(εβ) = 0.2236… mm and σ' = √(ε/β) for ε = 5 nm, β = 10 m: checked as
  σ² = 5 × 10⁻⁸ m² and σ'² = 5 × 10⁻¹⁰.
* `lhc_star`: γ = 7 TeV/0.938272 GeV, ε = 3.75 µm/γ, σ*² = ε · 0.55 m lies in
  (2.76, 2.77) × 10⁻¹⁰ m², i.e. σ* ≈ 16.6 µm.
* `thermal`: ε_n = σ_x √(kT/mc²) with σ_x = 0.5 mm and kT = 0.1 eV: ε_n² ∈ (4.89, 4.90) × 10⁻¹⁴ m².
* `ring_eq`: C_q γ² (2π/64)³ for a 6 GeV ring lies in (4.99, 5.00) × 10⁻⁸ m (F = 1).
-/

namespace WikiPhysics.BeamEmittance

noncomputable section

theorem cs_invariant (ε β ψ : ℝ) (hε : 0 ≤ ε) (hβ : 0 < β) :
    (Real.sqrt (ε * β) * Real.cos ψ) ^ 2 / β + β * (-(Real.sqrt (ε / β) * Real.sin ψ)) ^ 2 = ε := by
  have h1 : Real.sqrt (ε * β) ^ 2 = ε * β := Real.sq_sqrt (by positivity)
  have h2 : Real.sqrt (ε / β) ^ 2 = ε / β := Real.sq_sqrt (by positivity)
  have hs := Real.sin_sq_add_cos_sq ψ
  have e1 : (Real.sqrt (ε * β) * Real.cos ψ) ^ 2 = ε * β * Real.cos ψ ^ 2 := by rw [mul_pow, h1]
  have e2 : (-(Real.sqrt (ε / β) * Real.sin ψ)) ^ 2 = ε / β * Real.sin ψ ^ 2 := by
    rw [neg_sq, mul_pow, h2]
  rw [e1, e2]
  have hb : β ≠ 0 := hβ.ne'
  have f1 : ε * β * Real.cos ψ ^ 2 / β = ε * Real.cos ψ ^ 2 := by
    first | (field_simp; ring) | field_simp
  have f2 : β * (ε / β * Real.sin ψ ^ 2) = ε * Real.sin ψ ^ 2 := by
    first | (field_simp; ring) | field_simp
  rw [f1, f2]
  linear_combination ε * hs

theorem drift_preserves (s11 s12 s22 L : ℝ) :
    (s11 + 2 * L * s12 + L ^ 2 * s22) * s22 - (s12 + L * s22) ^ 2 = s11 * s22 - s12 ^ 2 := by ring

theorem lens_preserves (s11 s12 s22 k : ℝ) :
    s11 * (s22 - 2 * k * s12 + k ^ 2 * s11) - (s12 - k * s11) ^ 2 = s11 * s22 - s12 ^ 2 := by ring

theorem four_particles :
    ((1:ℝ)^2 + 1^2 + 0.5^2 + 0.5^2) / 4 = 0.625 ∧
    ((0.5:ℝ)^2 + 0.5^2 + 1^2 + 1^2) / 4 = 0.625 ∧
    ((1:ℝ) * 0.5 + (-1) * (-0.5) + 0.5 * (-1) + (-0.5) * 1) / 4 = 0 ∧
    ((1.5:ℝ)^2 + 1.5^2 + 0.5^2 + 0.5^2) / 4 = 1.25 ∧
    ((1.5:ℝ) * 0.5 + (-1.5) * (-0.5) + (-0.5) * (-1) + 0.5 * 1) / 4 = 0.625 ∧
    (0.625:ℝ) * 0.625 - 0 ^ 2 = 0.390625 ∧ (1.25:ℝ) * 0.625 - 0.625 ^ 2 = 0.390625 := by
  norm_num

/-- Screen size squared in the quadrupole scan. -/
def scan (k : ℝ) : ℝ := (1 - 2 * k) ^ 2 * 1 + 2 * (1 - 2 * k) * 2 * 0 + 2 ^ 2 * (1 / 4)

theorem quad_scan : (∀ k, scan (1 / 2) ≤ scan k) ∧ scan (1 / 2) = 1 ∧ Real.sqrt (1 * (1 / 4) - 0 ^ 2) = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro k; unfold scan; nlinarith [sq_nonneg (1 - 2 * k)]
  · unfold scan; norm_num
  · rw [show (1 : ℝ) * (1 / 4) - 0 ^ 2 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem waist_sizes : (5e-9 : ℝ) * 10 = 5e-8 ∧ (5e-9 : ℝ) / 10 = 5e-10 := by norm_num

theorem lhc_star :
    (2.76e-10 : ℝ) < 3.75e-6 / (7e12 / 938.272e6) * 0.55 ∧
    3.75e-6 / (7e12 / 938.272e6) * 0.55 < (2.77e-10 : ℝ) := by
  constructor <;> norm_num

theorem thermal : (4.89e-14 : ℝ) < (0.5e-3) ^ 2 * (0.1 / 511e3) ∧ (0.5e-3 : ℝ) ^ 2 * (0.1 / 511e3) < 4.90e-14 := by
  constructor <;> norm_num

theorem ring_eq :
    (4.99e-8 : ℝ) < 3.832e-13 * (6e9 / 0.511e6) ^ 2 * (2 * Real.pi / 64) ^ 3 ∧
    3.832e-13 * (6e9 / 0.511e6) ^ 2 * (2 * Real.pi / 64) ^ 3 < (5.00e-8 : ℝ) := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have c1 : (3.141592 : ℝ) ^ 3 < Real.pi ^ 3 := pow_lt_pow_left₀ p1 (by norm_num) (by norm_num)
  have c2 : Real.pi ^ 3 < (3.141593 : ℝ) ^ 3 := pow_lt_pow_left₀ p2 (by positivity) (by norm_num)
  have e : 3.832e-13 * (6e9 / 0.511e6) ^ 2 * (2 * Real.pi / 64) ^ 3
      = (3.832e-13 * (6e9 / 0.511e6) ^ 2 * (2 / 64) ^ 3) * Real.pi ^ 3 := by ring
  rw [e]
  constructor <;> nlinarith

end

end WikiPhysics.BeamEmittance
