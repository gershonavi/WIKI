import WikiPhysics.Basic

/-!
# Timeline of fundamental physics discoveries — CP violation in neutral kaons (1964)

* Experimental axiom: |η₊₋| = |A(K_L → π⁺π⁻)/A(K_S → π⁺π⁻)| = (2.232 ± 0.011) × 10⁻³
  (Particle Data Group; quoted 1σ).
* Within (consistency): |ε| = 2.228 × 10⁻³, since η₊₋ = ε + ε′ and |ε′/ε| ≈ 1.7 × 10⁻³.
* Excluded: exact CP conservation (η₊₋ = 0), and the neutral-mode value |η₀₀| = 2.220 × 10⁻³
  (η₀₀ = ε − 2ε′ differs from η₊₋ — direct CP violation).
* Calculation: B(K_L → π⁺π⁻) = |η₊₋|² · (τ_L/τ_S) · B(K_S → π⁺π⁻), with τ_L = 5.116 × 10⁻⁸ s,
  τ_S = 8.954 × 10⁻¹¹ s, B(K_S → π⁺π⁻) = 0.6920, lies between 1.95 × 10⁻³ and 1.99 × 10⁻³.
-/

namespace WikiPhysics.TimelineOfFundamentalPhysicsDiscoveries

/-- |η₊₋| in units of 10⁻³. -/
axiom etaPM : ℝ
axiom pdg : (pm 2.232 0.011).mem etaPM

theorem epsilon_within_error_bar : (pm 2.232 0.011).mem (2.228 : ℝ) := by
  constructor <;> norm_num

theorem cp_conservation_excluded : ¬ (pm 2.232 0.011).mem (0 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

theorem eta00_excluded : ¬ (pm 2.232 0.011).mem (2.220 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

/-- B(K_L → π⁺π⁻) in units of 10⁻³ (|η₊₋|² carries 10⁻⁶, so divide by 1000). -/
noncomputable def brKLpipi : ℝ := etaPM ^ 2 * (5.116e-8 / 8.954e-11 * 0.6920) / 1000

theorem br_window : 1.95 < brKLpipi ∧ brKLpipi < 1.99 := by
  obtain ⟨h1, h2⟩ := pdg
  change (2.232 : ℝ) - 0.011 ≤ etaPM at h1
  change etaPM ≤ (2.232 : ℝ) + 0.011 at h2
  have hr1 : (395.40 : ℝ) < 5.116e-8 / 8.954e-11 * 0.6920 := by norm_num
  have hr2 : 5.116e-8 / 8.954e-11 * 0.6920 < (395.42 : ℝ) := by norm_num
  have q1 : (2.221 : ℝ) ^ 2 ≤ etaPM ^ 2 := by nlinarith
  have q2 : etaPM ^ 2 ≤ (2.243 : ℝ) ^ 2 := by nlinarith
  unfold brKLpipi
  constructor <;> nlinarith

end WikiPhysics.TimelineOfFundamentalPhysicsDiscoveries
