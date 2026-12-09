import WikiPhysics.Basic

/-!
# ALMA — interferometer resolution and the shadow of M87*

* Experimental axiom: ring diameter of M87* measured by the Event Horizon Telescope (with phased ALMA),
  42 ± 3 μas (EHT Collaboration, ApJL 875, L1 (2019)).
* Theory: Schwarzschild shadow θ = 2√27 GM/(c²D) with M = 6.6 × 10⁹ M☉ (stellar dynamics) and D = 16.8 Mpc
  → 40.3 μas — inside.
* Excluded: the gas-dynamics mass 3.5 × 10⁹ M☉ (21.4 μas) and the bare horizon 4GM/(c²D) (15.5 μas).
* Worked numbers: λ/B for ALMA, the number of baselines 66·65/2.
-/

namespace WikiPhysics.ALMA

axiom ring : ℝ
axiom ring_measured : (pm 42 3).mem ring

/-- GM/(c² D) in microarcseconds for M in solar masses and D in Mpc. -/
noncomputable def gmcd (M D : ℝ) : ℝ :=
  6.67430e-11 * (M * 1.98847e30) / 299792458 ^ 2 / (D * 3.0856775814913673e22) * 206264.806e6

theorem gmcd_value : 3.87 < gmcd 6.6e9 16.8 ∧ gmcd 6.6e9 16.8 < 3.88 := by
  unfold gmcd; constructor <;> norm_num

theorem sqrt27 : (5.196 : ℝ) < Real.sqrt 27 ∧ Real.sqrt 27 < 5.1962 := by
  constructor
  · exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem shadow_within_error_bar : (pm 42 3).mem (2 * Real.sqrt 27 * gmcd 6.6e9 16.8) := by
  obtain ⟨a1, a2⟩ := gmcd_value; obtain ⟨b1, b2⟩ := sqrt27
  constructor
  · change (42:ℝ) - 3 ≤ _; nlinarith
  · change _ ≤ (42:ℝ) + 3; nlinarith

theorem gas_mass_excluded : ¬ (pm 42 3).mem (2 * Real.sqrt 27 * gmcd 3.5e9 16.8) := by
  have a : gmcd 3.5e9 16.8 < 2.06 := by unfold gmcd; norm_num
  have hpos : 0 < gmcd 3.5e9 16.8 := by unfold gmcd; norm_num
  obtain ⟨_, b2⟩ := sqrt27
  rintro ⟨h1, _⟩; change (42:ℝ) - 3 ≤ _ at h1; nlinarith

theorem horizon_excluded : ¬ (pm 42 3).mem (4 * gmcd 6.6e9 16.8) := by
  obtain ⟨_, a2⟩ := gmcd_value
  rintro ⟨h1, _⟩; change (42:ℝ) - 3 ≤ _ at h1; linarith

/-- ALMA at 1 mm with a 16 km baseline: λ/B in mas is between 12.8 and 13. -/
theorem alma_resolution : (12.8 : ℝ) < 1e-3 / 16e3 * 206264.806e3 ∧ (1e-3 / 16e3 * 206264.806e3 : ℝ) < 13 := by
  constructor <;> norm_num

theorem baselines : (66 * 65 / 2 : ℕ) = 2145 := by norm_num

end WikiPhysics.ALMA
