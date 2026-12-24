import WikiPhysics.AngularVelocityTensor

/-!
# Swirling of draining water — why the Coriolis effect does not decide the bathtub vortex

* Experimental axiom (reused from `AngularVelocityTensor`): Earth's rotation rate
  Ω = 7.2921151467 × 10⁻⁵ s⁻¹ (bar ±2 × 10⁻¹² s⁻¹, ours).
* Theory: Coriolis parameter f = 2Ω sin φ; at φ = 30° (sin φ = 1/2 exactly) f = Ω.
  Rossby number Ro = U/(fL). For a bathtub with residual flow U = 1 cm/s over L = 0.5 m at 30°:
  Ro ∈ (274, 275). Propagation only.
* Exclusion (weak, order of magnitude): Ro ≤ 1 — Coriolis-dominated drainage — is excluded for
  these household parameters. The Shapiro/Trefethen experiments achieve the opposite regime only
  by letting the water settle for many hours (U → tiny).
* Algebra: conservation of angular momentum ω r² = const amplifies an initial rotation by
  (R/r)²; and the inertial time 1/f at 30° exceeds 3.8 hours.
-/

namespace WikiPhysics.DrainVortex
open WikiPhysics.AngularVelocityTensor

noncomputable def rossby (Ω U L : ℝ) : ℝ := U / (2 * Ω * (1 / 2) * L)

theorem rossby_within (Ω : ℝ) (h : earthOmega.mem Ω) :
    (274 : ℝ) < rossby Ω 0.01 0.5 ∧ rossby Ω 0.01 0.5 < 275 := by
  obtain ⟨h1, h2⟩ := h
  have h1' : (7.2921151467e-5 - 2e-12 : ℝ) ≤ Ω := h1
  have h2' : Ω ≤ (7.2921151467e-5 + 2e-12 : ℝ) := h2
  have hpos : (0 : ℝ) < 2 * Ω * (1 / 2) * 0.5 := by nlinarith
  unfold rossby
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

theorem coriolis_dominated_excluded (Ω : ℝ) (h : earthOmega.mem Ω) : ¬ rossby Ω 0.01 0.5 ≤ 1 := by
  intro hle; have := (rossby_within Ω h).1; linarith

theorem amplification (ω₀ R r : ℝ) (hr : r ≠ 0) :
    (ω₀ * R ^ 2 / r ^ 2) * r ^ 2 = ω₀ * R ^ 2 := by
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 hr)]

theorem inertial_time (Ω : ℝ) (h : earthOmega.mem Ω) : 3.8 * 3600 < 1 / Ω := by
  obtain ⟨h1, h2⟩ := h
  have h1' : (7.2921151467e-5 - 2e-12 : ℝ) ≤ Ω := h1
  have h2' : Ω ≤ (7.2921151467e-5 + 2e-12 : ℝ) := h2
  have hpos : (0 : ℝ) < Ω := by linarith
  rw [lt_div_iff₀ hpos]; nlinarith

end WikiPhysics.DrainVortex
