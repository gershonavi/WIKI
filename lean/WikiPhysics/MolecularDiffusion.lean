import WikiPhysics.Basic

/-!
# Molecular diffusion (פעפוע מולקולרי)

* Random walk: N independent steps ±ℓ give ⟨x²⟩ = Nℓ² = 2Dt with D = ℓ²/2τ, t = Nτ.
* The Gaussian c = (4πDt)^(-1/2) e^(−x²/4Dt) solves ∂c/∂t = D ∂²c/∂x²: with c = A(t)e^φ,
  ∂ₜ ln c = −1/2t + x²/4Dt² and ∂ₓ² c / c = x²/4D²t² − 1/2Dt — they agree after × D.
* Equimolar counter-diffusion: N_A = −N_B and dP_B/dx = −dP_A/dx force D_AB = D_BA.
* Water self-diffusion (Holz, Heil, Sacco 2000): 2.299 × 10⁻⁹ m²/s at 25 °C, 1.261 × 10⁻⁹ at 4 °C.
  rms displacement in 1 s (3D) ≈ 0.117 mm; 1 cm in 1D takes ≈ 6 h.
* Stokes–Einstein with a fixed molecular radius predicts D(25 °C)/D(4 °C) = (T₂₅/T₄)(η₄/η₂₅) ≈ 1.89;
  the measured ratio 1.82 excludes it.
-/

namespace WikiPhysics.MolecularDiffusion

open Real

theorem random_walk_D (N ℓ τ : ℝ) (hτ : τ ≠ 0) : N * ℓ ^ 2 = 2 * (ℓ ^ 2 / (2 * τ)) * (N * τ) := by
  field_simp

/-- The expansion of ⟨(x + s)²⟩ with ⟨s⟩ = 0 and s² = ℓ²: one step adds ℓ². -/
theorem step_adds (x2 ℓ : ℝ) : x2 + 2 * 0 + ℓ ^ 2 = x2 + ℓ ^ 2 := by ring

theorem gaussian_solves (D t x : ℝ) (hD : D ≠ 0) (ht : t ≠ 0) :
    -1 / (2 * t) + x ^ 2 / (4 * D * t ^ 2) = D * (x ^ 2 / (4 * D ^ 2 * t ^ 2) - 1 / (2 * D * t)) := by
  field_simp; ring

theorem counterdiffusion_symmetric (DAB DBA RT g : ℝ) (hRT : RT ≠ 0) (hg : g ≠ 0)
    (h : -DAB / RT * g = -(-DBA / RT * (-g))) : DAB = DBA := by
  have h2 : (DBA - DAB) * (g / RT) = 0 := by
    have : -DAB / RT * g - -(-DBA / RT * (-g)) = 0 := by rw [h]; ring
    rw [← this]; ring
  rcases mul_eq_zero.mp h2 with h1 | h1
  · linarith
  · exact absurd h1 (div_ne_zero hg hRT)

/-! ## Water -/

axiom D25 : ℝ
axiom D4 : ℝ
axiom D25_bar : (pm 2.299e-9 0.002e-9).mem D25
axiom D4_bar : (pm 1.261e-9 0.002e-9).mem D4

theorem rms_one_second :
    1.17e-4 < √(6 * 2.299e-9 * 1) ∧ √(6 * 2.299e-9 * 1) < 1.18e-4 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- t = x²/2D for 1 cm: between 21 000 and 22 000 s (about 6 hours). -/
theorem one_centimetre : 21000 < (1e-2 : ℝ) ^ 2 / (2 * 2.299e-9) ∧ (1e-2 : ℝ) ^ 2 / (2 * 2.299e-9) < 22000 := by
  constructor <;> norm_num

/-- Oxygen across a 1 μm alveolar wall (D ≈ 2 × 10⁻⁹ m²/s): a quarter of a millisecond. -/
theorem alveolar : (1e-6 : ℝ) ^ 2 / (2 * 2e-9) = 2.5e-4 := by norm_num

theorem measured_ratio : 1.818 < D25 / D4 ∧ D25 / D4 < 1.828 := by
  have h1 := D25_bar; have h2 := D4_bar
  unfold Bar.mem pm at h1 h2
  have hpos : 0 < D4 := by norm_num at h2; linarith [h2.1]
  constructor
  · rw [lt_div_iff₀ hpos]; norm_num at h1 h2; nlinarith [h1.1, h2.2]
  · rw [div_lt_iff₀ hpos]; norm_num at h1 h2; nlinarith [h1.2, h2.1]

/-- Stokes–Einstein, D ∝ T/η, with η(4 °C) = 1.5673 and η(25 °C) = 0.8900 mPa·s. -/
theorem stokes_einstein_ratio :
    1.89 < (298.15 : ℝ) / 277.15 * (1.5673 / 0.8900) ∧ (298.15 : ℝ) / 277.15 * (1.5673 / 0.8900) < 1.90 := by
  constructor <;> norm_num

theorem stokes_einstein_excluded : D25 / D4 < (298.15 : ℝ) / 277.15 * (1.5673 / 0.8900) := by
  linarith [measured_ratio.2, stokes_einstein_ratio.1]

end WikiPhysics.MolecularDiffusion
