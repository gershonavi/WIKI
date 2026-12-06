import WikiPhysics.Basic

/-!
# Planck postulate (הנחת פלאנק)

* **Mean energy of an oscillator** with levels nhν (n = 0, 1, 2, …): with q = e^{−x}, x = hν/kT,
  Σ n qⁿ / Σ qⁿ = q/(1 − q) = 1/(eˣ − 1). The geometric-series identity is proved for |q| < 1
  in the form (1 − q)·q/(1 − q)² = q/(1 − q).
* **Classical limit**: 1/(eˣ − 1) ≥ 1/x − 1 (from eˣ ≤ 1/(1−x)… here via eˣ ≥ 1 + x giving the upper
  bound 1/(eˣ − 1) ≤ 1/x): Planck's mean energy never exceeds the equipartition value kT.
* Numbers at 300 K: for ν = 1 THz, x ∈ (0.159, 0.161); for visible light (500 THz), x ∈ (79.9, 80.0).
* **Photoelectric effect** (sodium, W = 2.28 eV, λ = 400 nm): photon energy hc/λe ∈ (3.099, 3.100) eV,
  kinetic energy ∈ (0.819, 0.820) eV, threshold hc/We ∈ (543.7, 543.9) nm.
* **Bohr / Balmer-α.** λ = 36(1 + mₑ/m_p)/(5R∞): between 656.469 and 656.470 nm (vacuum).
  Measured (vacuum, centroid of the fine-structure components): 656.461 ± 0.010 nm — inside.
  Infinite nuclear mass (656.112 nm) is excluded.
-/

namespace WikiPhysics.PlanckPostulate

/-- Geometric series bookkeeping behind ⟨n⟩ = q/(1 − q). -/
theorem mean_occupation (q : ℝ) (hq : q ≠ 1) : (q / (1 - q) ^ 2) / (1 / (1 - q)) = q / (1 - q) := by
  have h : (1 - q) ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  field_simp
  ring

/-- Planck's mean energy (in units of kT) never exceeds the classical value 1. -/
theorem below_equipartition (x : ℝ) (hx : 0 < x) : x / (Real.exp x - 1) ≤ 1 := by
  have h := Real.add_one_le_exp x
  have hpos : 0 < Real.exp x - 1 := by linarith
  rw [div_le_one hpos]; linarith

theorem x_terahertz : (0.159 : ℝ) < h * 1e12 / (kB * 300) ∧ h * 1e12 / (kB * 300) < 0.161 := by
  unfold h kB; constructor <;> norm_num

theorem x_visible : (79.9 : ℝ) < h * 5e14 / (kB * 300) ∧ h * 5e14 / (kB * 300) < 80.0 := by
  unfold h kB; constructor <;> norm_num

theorem photon_400nm : (3.099 : ℝ) < h * c / 400e-9 / e ∧ h * c / 400e-9 / e < 3.100 := by
  unfold h c e; constructor <;> norm_num

theorem sodium_kinetic : (0.819 : ℝ) < h * c / 400e-9 / e - 2.28 ∧ h * c / 400e-9 / e - 2.28 < 0.820 := by
  unfold h c e; constructor <;> norm_num

theorem sodium_threshold : (543.7e-9 : ℝ) < h * c / (2.28 * e) ∧ h * c / (2.28 * e) < 543.9e-9 := by
  unfold h c e; constructor <;> norm_num

/-- Balmer-α in vacuum with the reduced-mass correction, metres. -/
noncomputable def balmerAlpha : ℝ := 36 * (1 + 9.1093837139e-31 / 1.67262192595e-27) / (5 * 10973731.568157)

theorem balmerAlpha_bounds : (656.469e-9 : ℝ) < balmerAlpha ∧ balmerAlpha < 656.470e-9 := by
  unfold balmerAlpha; constructor <;> norm_num

axiom hAlpha : ℝ
axiom hAlpha_bar : (pm 656.461e-9 0.010e-9).mem hAlpha

theorem bohr_within_error_bar : (pm 656.461e-9 0.010e-9).mem balmerAlpha := by
  obtain ⟨h1, h2⟩ := balmerAlpha_bounds
  constructor
  · show (656.461e-9 : ℝ) - 0.010e-9 ≤ balmerAlpha; linarith
  · show balmerAlpha ≤ (656.461e-9 : ℝ) + 0.010e-9; linarith

theorem infinite_mass_excluded : ¬ (pm 656.461e-9 0.010e-9).mem (36 / (5 * 10973731.568157)) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Compton wavelength h/(mₑc) between 2.4263 and 2.4264 pm. -/
theorem compton_wavelength : (2.4263e-12 : ℝ) < h / (9.1093837139e-31 * c) ∧ h / (9.1093837139e-31 * c) < 2.4264e-12 := by
  unfold h c; constructor <;> norm_num

end WikiPhysics.PlanckPostulate
