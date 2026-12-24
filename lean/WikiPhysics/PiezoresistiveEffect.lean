import WikiPhysics.Basic

/-!
# Piezoresistive (tensoresistive) effect — gauge factor of metals and silicon

* Axiom: shear piezoresistance coefficient of p-type silicon, π₄₄ = (138.1 ± 5) × 10⁻¹¹ Pa⁻¹
  (Smith 1954, ρ ≈ 7.8 Ω·cm; the bar is ours).
* Theory: R = ρL/A. For a bar stretched by ε with Poisson ratio ν,
  dR/R = (1 + 2ν) ε + dρ/ρ; the gauge factor is GF = 1 + 2ν + (dρ/ρ)/ε (proved below in its
  first-order algebraic form). Along ⟨110⟩ in p-Si, π_l ≈ π₄₄/2 and dρ/ρ = π_l σ = π_l E ε, so
  GF ≈ π₄₄ E/2 with E₁₁₀ = 169 GPa (taken as exact): GF ∈ [112.4, 121.0]. Propagation only.
* Exclusion: the metal-like value GF ≈ 2 is excluded for p-Si — consistent with the source
  statement that semiconductor gauge factors reach the hundreds.
-/

namespace WikiPhysics.PiezoresistiveEffect

def pi44 : Bar := ⟨138.1e-11 - 5e-11, 138.1e-11 + 5e-11⟩

axiom p44 : ℝ
axiom p44_measured : pi44.mem p44

/-- First-order expansion: with L → L(1+ε), cross-section A → A(1 − 2νε),
dR/R = (1+ε)(1+δ)/(1−2νε) − 1 ≈ ε + 2νε + δ; exact identity of the linearised form. -/
theorem gauge_factor_linear (ε ν δ : ℝ) (hε : ε ≠ 0) : ((1 + 2 * ν) * ε + δ) / ε = 1 + 2 * ν + δ / ε := by
  field_simp <;> ring

noncomputable def gfSilicon (p : ℝ) : ℝ := p / 2 * 169e9

theorem gf_within (p : ℝ) (hp : pi44.mem p) : (112.4 : ℝ) ≤ gfSilicon p ∧ gfSilicon p ≤ 121.0 := by
  obtain ⟨h1, h2⟩ := hp
  have h1' : (138.1e-11 - 5e-11 : ℝ) ≤ p := h1
  have h2' : p ≤ (138.1e-11 + 5e-11 : ℝ) := h2
  unfold gfSilicon
  constructor <;> nlinarith

theorem metal_value_excluded (p : ℝ) (hp : pi44.mem p) : gfSilicon p ≠ 2 := by
  intro h; have := (gf_within p hp).1; rw [h] at this; norm_num at this

end WikiPhysics.PiezoresistiveEffect
