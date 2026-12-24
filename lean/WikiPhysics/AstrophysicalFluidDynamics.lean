import WikiPhysics.Basic

/-!
# Astrophysical fluid dynamics — Jeans length, strong shocks, continuity

* Experimental axiom: Newton's constant G = (6.67430 ± 0.00015) × 10⁻¹¹ m³ kg⁻¹ s⁻²
  (CODATA 2018).
* Propagated: for a fiducial molecular-cloud core (c_s² = 35408 m²/s², i.e. T = 10 K, μ = 2.33;
  ρ = 3.899 × 10⁻¹⁸ kg/m³, n ≈ 1000 cm⁻³; both taken as exact here) the Jeans length satisfies
  λ_J² = π c_s²/(Gρ) ∈ [4.274, 4.275] × 10³² m², i.e. λ_J ≈ 0.67 pc. This only propagates the G
  bar (tiny); the cloud parameters are illustrative.
* Weak exclusion: dropping the factor π (λ² = c_s²/(Gρ)) gives a value outside this range.
* Algebra: Rankine–Hugoniot strong-shock compression (γ+1)/(γ−1) = 4 for γ = 5/3; steady
  spherical wind ρ v r² = const ⇒ ρ ∝ r⁻² at constant v; Jeans dispersion relation sign change.
-/

namespace WikiPhysics.AstrophysicalFluidDynamics

def gravConst : Bar := ⟨6.67430e-11 - 0.00015e-11, 6.67430e-11 + 0.00015e-11⟩

axiom G : ℝ
axiom G_measured : gravConst.mem G

noncomputable def jeansLenSq (g : ℝ) : ℝ := Real.pi * 35408 / (g * 3.899e-18)

theorem jeans_within (g : ℝ) (hg : gravConst.mem g) :
    (4.274e32 : ℝ) ≤ jeansLenSq g ∧ jeansLenSq g ≤ (4.275e32 : ℝ) := by
  obtain ⟨h1, h2⟩ := hg
  have h1' : (6.67430e-11 - 0.00015e-11 : ℝ) ≤ g := h1
  have h2' : g ≤ (6.67430e-11 + 0.00015e-11 : ℝ) := h2
  have hp1 := Real.pi_gt_d4
  have hp2 := Real.pi_lt_d4
  have hpos : (0 : ℝ) < g * 3.899e-18 := by
    have : (0 : ℝ) < g := by linarith
    positivity
  unfold jeansLenSq
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith

theorem no_pi_excluded (g : ℝ) (hg : gravConst.mem g) :
    jeansLenSq g ≠ 35408 / (g * 3.899e-18) := by
  intro h
  obtain ⟨h1, h2⟩ := hg
  have h1' : (6.67430e-11 - 0.00015e-11 : ℝ) ≤ g := h1
  have hgpos : (0 : ℝ) < g * 3.899e-18 := by
    have : (0 : ℝ) < g := by linarith
    positivity
  unfold jeansLenSq at h
  have := Real.pi_gt_three
  have e := (div_left_inj' hgpos.ne').mp h
  linarith

theorem strong_shock : ((5 / 3 : ℝ) + 1) / ((5 / 3) - 1) = 4 := by norm_num

theorem wind_density (ρ₁ r₁ r v : ℝ) (hr : r ≠ 0) :
    (ρ₁ * r₁ ^ 2 / r ^ 2) * v * r ^ 2 = ρ₁ * v * r₁ ^ 2 := by
  rw [show (ρ₁ * r₁ ^ 2 / r ^ 2) * v * r ^ 2 = ρ₁ * v * r₁ ^ 2 * (r ^ 2 / r ^ 2) by ring,
    div_self (pow_ne_zero 2 hr), mul_one]

/-- ω² = c²k² − 4πGρ is negative exactly when k² < 4πGρ/c². -/
theorem jeans_dispersion (c k Gρ : ℝ) (hc : 0 < c) :
    c ^ 2 * k ^ 2 - 4 * Real.pi * Gρ < 0 ↔ k ^ 2 < 4 * Real.pi * Gρ / c ^ 2 := by
  rw [lt_div_iff₀ (by positivity)]; constructor <;> intro h <;> linarith

end WikiPhysics.AstrophysicalFluidDynamics
