import WikiPhysics.Basic

/-!
# Magnetic resonance (תהודה מגנטית)

* Rabi formula P(t) = Ω²/(Ω²+Δ²) · sin²(√(Ω²+Δ²) t/2): on resonance a π pulse (Ωt = π)
  flips the spin with certainty; off resonance the maximum is Ω²/(Ω²+Δ²) < 1.
* Larmor frequencies: protons 42.577 MHz/T (64 MHz at 1.5 T, 128 MHz at 3 T),
  electrons 28.025 GHz/T (9.81 GHz at 0.35 T, X-band EPR).
* Experiment (CODATA 2018): free-proton γ_p/2π = 42.577 478 518(18) MHz/T.
  A Dirac point proton (g = 2) would give 2·μ_N/h ≈ 15.245 MHz/T — excluded.
-/

namespace WikiPhysics.MagneticResonance

open Real

noncomputable def rabi (Ω Δ t : ℝ) : ℝ :=
  Ω ^ 2 / (Ω ^ 2 + Δ ^ 2) * sin (√(Ω ^ 2 + Δ ^ 2) * t / 2) ^ 2

/-- On resonance, a π pulse flips the spin with probability 1. -/
theorem pi_pulse (Ω : ℝ) (hΩ : 0 < Ω) : rabi Ω 0 (π / Ω) = 1 := by
  unfold rabi
  have h1 : √(Ω ^ 2 + 0 ^ 2) = Ω := by
    rw [show Ω ^ 2 + (0:ℝ) ^ 2 = Ω ^ 2 by ring, Real.sqrt_sq hΩ.le]
  rw [h1, show Ω * (π / Ω) / 2 = π / 2 by field_simp]
  simp
  field_simp

/-- Off resonance, the flip probability never exceeds Ω²/(Ω²+Δ²). -/
theorem off_resonance_bound (Ω Δ t : ℝ) (hΩ : Ω ≠ 0) :
    rabi Ω Δ t ≤ Ω ^ 2 / (Ω ^ 2 + Δ ^ 2) := by
  unfold rabi
  have hpos : 0 ≤ Ω ^ 2 / (Ω ^ 2 + Δ ^ 2) := by positivity
  have hs : sin (√(Ω ^ 2 + Δ ^ 2) * t / 2) ^ 2 ≤ 1 := sin_sq_le_one _
  nlinarith

/-- Detuning Δ = Ω halves the maximum. -/
theorem half_at_detuning (Ω : ℝ) (hΩ : Ω ≠ 0) : Ω ^ 2 / (Ω ^ 2 + Ω ^ 2) = 1 / 2 := by
  field_simp; ring

theorem mri_15T : (42.577 : ℝ) * 1.5 = 63.8655 := by norm_num
theorem mri_3T : (42.577 : ℝ) * 3 = 127.731 := by norm_num
theorem epr_xband : (28.025 : ℝ) * 0.35 = 9.80875 := by norm_num

/-- Free-proton gyromagnetic ratio over 2π, MHz/T (CODATA 2018). -/
axiom gammaP : ℝ
axiom gammaP_bar : (pm 42.577478518 0.000000018).mem gammaP

/-- Nuclear magneton over h, MHz/T: e/(4π m_p) ≈ 7.6226. -/
noncomputable def muN_over_h : ℝ := e / (4 * π * 1.67262192369e-27) / 1e6

theorem muN_bounds : 7.62 < muN_over_h ∧ muN_over_h < 7.63 := by
  unfold muN_over_h e
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by norm_num), lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num), div_lt_iff₀ (by positivity)]; nlinarith

/-- A structureless Dirac proton (g = 2) is excluded: 2·μ_N/h < 15.3 MHz/T. -/
theorem dirac_proton_excluded : ¬ (pm 42.577478518 0.000000018).mem (2 * muN_over_h) := by
  rintro ⟨h1, _⟩
  have := muN_bounds.2
  norm_num at h1
  linarith

end WikiPhysics.MagneticResonance
