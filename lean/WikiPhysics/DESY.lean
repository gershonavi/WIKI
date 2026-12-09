import WikiPhysics.Basic

/-!
# DESY — B⁰–B̄⁰ mixing at ARGUS and the free-electron-laser wavelength

* Experimental axiom: ARGUS at DORIS, time-integrated B_d mixing probability χ_d = 0.17 ± 0.05
  (Phys. Lett. B 192, 245 (1987)).
* Theory: χ = x²/(2(1 + x²)) with today's x_d = Δm_d τ = 0.5065 ps⁻¹ × 1.519 ps → 0.186 — inside.
* Excluded: no mixing (χ = 0) and full mixing (χ = 1/2).
* Worked numbers: the integral ∫e^{−t/τ} sin²(Δm t/2) dt / τ = χ (checked algebraically),
  and the European XFEL wavelength λ_u(1 + K²/2)/(2γ²).
-/

namespace WikiPhysics.DESY

axiom chi : ℝ
axiom chi_measured : (pm 0.17 0.05).mem chi

noncomputable def chiOf (x : ℝ) : ℝ := x ^ 2 / (2 * (1 + x ^ 2))

theorem mixing_within_error_bar : (pm 0.17 0.05).mem (chiOf (0.5065 * 1.519)) := by
  unfold chiOf; constructor <;> norm_num

theorem no_mixing_excluded : ¬ (pm 0.17 0.05).mem (chiOf 0) := by
  unfold chiOf; rintro ⟨h1, _⟩; norm_num at h1

theorem full_mixing_excluded : ¬ (pm 0.17 0.05).mem (1 / 2) := by
  rintro ⟨_, h2⟩; norm_num at h2

/-- The exponential integrals: ∫₀^∞ e^{−t/τ} dt = τ and ∫₀^∞ e^{−t/τ} cos(Δm t) dt = τ/(1 + x²).
Using sin² = (1 − cos)/2, the ratio is (1 − 1/(1 + x²))/2 = x²/(2(1 + x²)). -/
theorem chi_from_integrals (x : ℝ) : (1 - 1 / (1 + x ^ 2)) / 2 = chiOf x := by
  have h : 1 + x ^ 2 ≠ 0 := by positivity
  unfold chiOf; field_simp; ring

theorem chi_bounded (x : ℝ) : chiOf x < 1 / 2 := by
  unfold chiOf
  have h : 0 < 2 * (1 + x ^ 2) := by positivity
  rw [div_lt_iff₀ h]; nlinarith

/-- European XFEL: 0.04 · (1 + 9/2) / (2 γ²) with γ = 17500/0.51099895, between 0.093 and 0.095 nm. -/
theorem xfel_wavelength :
    (0.093e-9 : ℝ) < 0.04 * (1 + 3 ^ 2 / 2) / (2 * (17500 / 0.51099895) ^ 2) ∧
    0.04 * (1 + 3 ^ 2 / 2) / (2 * (17500 / 0.51099895 : ℝ) ^ 2) < 0.095e-9 := by
  constructor <;> norm_num

end WikiPhysics.DESY
