import WikiPhysics.Basic

/-!
# The Abrikosov vortex — flux quantum, vortex lattice, and where clean niobium sits

* Experimental axiom: Ginzburg–Landau parameter of clean niobium from low-energy muon spin
  spectroscopy (McFadden et al., Phys. Rev. B 113, L060508 (2026)): κ = 0.70 ± 0.05,
  from λ_L = 29.1(10) nm and ξ₀ = 39.9(25) nm.
* Within: the type-I/type-II boundary κ = 1/√2 = √2/2 ≈ 0.7071 lies inside the bar — clean
  niobium sits on the boundary, so whether it hosts Abrikosov vortices is decided by impurities.
* Excluded: κ = 1 (a value often quoted for niobium) and the strongly type-II κ = 50 of cuprates.
* Calculations: the flux quantum h/(2e) = 2.0678338…·10⁻¹⁵ Wb from the exact SI constants; the
  triangular-lattice spacing a² = 2Φ₀/(√3 B) at B = 1 T (√3 as a hypothesis), a ≈ 48.9 nm;
  the ratio 29.1/39.9 of the measured lengths is about 0.73.
-/

namespace WikiPhysics.AbrikosovVortex

axiom kappaNb : ℝ
axiom mcfadden2026 : (pm 0.70 0.05).mem kappaNb

/-- κ = 1/√2 = √2/2 lies in the measured bar. -/
theorem boundary_within_error_bar : (pm 0.70 0.05).mem (Real.sqrt 2 / 2) := by
  unfold pm Bar.mem
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h0 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

theorem kappa_one_excluded : ¬ (pm 0.70 0.05).mem (1 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem cuprate_kappa_excluded : ¬ (pm 0.70 0.05).mem (50 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

/-- Flux quantum Φ₀ = h/(2e) with the exact 2019 SI values. -/
noncomputable def phi0 : ℝ := 6.62607015e-34 / (2 * 1.602176634e-19)

theorem phi0_value : 2.0678338484e-15 ≤ phi0 ∧ phi0 ≤ 2.0678338485e-15 := by
  unfold phi0; constructor <;> norm_num

/-- Triangular vortex lattice at 1 T: a² = 2Φ₀/(√3·1). -/
theorem lattice_spacing_sq (s : ℝ) (hs : 1.7320508 < s ∧ s < 1.7320509) :
    2.3877e-15 ≤ 2 * phi0 / s ∧ 2 * phi0 / s ≤ 2.3878e-15 := by
  obtain ⟨h1, h2⟩ := hs
  obtain ⟨p1, p2⟩ := phi0_value
  have hpos : 0 < s := by linarith
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith

/-- 48.86 nm squared is 2.3874·10⁻¹⁵ m² and 48.87 nm squared is 2.3883·10⁻¹⁵ m², bracketing a². -/
theorem spacing_bracket : (48.86e-9 : ℝ) ^ 2 < 2.3877e-15 ∧ (2.3878e-15 : ℝ) < (48.87e-9) ^ 2 := by
  constructor <;> norm_num

theorem length_ratio : (0.72 : ℝ) < 29.1 / 39.9 ∧ (29.1 : ℝ) / 39.9 < 0.74 := by
  constructor <;> norm_num

end WikiPhysics.AbrikosovVortex
