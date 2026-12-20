import WikiPhysics.Basic

/-!
# List of quasiparticles — the roton gap of superfluid helium-4

* Experimental axiom: the roton energy gap at the saturated vapour pressure and low temperature,
  Δ/k_B = 8.68 ± 0.06 K. **Honesty note:** the bar is the spread of the values quoted from
  inelastic neutron scattering at low temperature and SVP (8.62 K in Glyde's compilation, 8.68 K at
  1.1 K in Donnelly & Barenghi's tables, 8.71 K extrapolated to T → 0), not a single published
  uncertainty; the gap itself falls slightly as the temperature rises.
* Within: the neutron value 0.742 meV quoted for T ≈ 1 K converts to 8.61 K — just outside, so it is
  *not* claimed; the within statement is the T → 0 value 8.712 K (Donnelly & Barenghi).
* Excluded: a gapless spectrum (Δ = 0), as for an ideal Bose gas, which would have no superfluid
  flow (Landau critical velocity zero), and the maxon energy 13.9 K, which is the other stationary
  point of the dispersion curve.
* Landau critical velocity v_L = Δ/p₀ with p₀/ħ = 1.91 Å⁻¹ lies between 57 and 60 m/s for every
  value in the bar.
-/

namespace WikiPhysics.ListOfQuasiparticles

/-- Roton gap Δ/k_B in kelvin. -/
axiom gapK : ℝ
axiom roton_gap : (pm 8.68 0.06).mem gapK

theorem zero_temperature_value_within_error_bar : (pm 8.68 0.06).mem (8.712 : ℝ) := by
  constructor <;> norm_num

theorem gapless_excluded : ¬ (pm 8.68 0.06).mem (0 : ℝ) := by
  rintro ⟨h, _⟩
  change (8.68 : ℝ) - 0.06 ≤ 0 at h
  norm_num at h

theorem maxon_excluded : ¬ (pm 8.68 0.06).mem (13.9 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

/-- Landau critical velocity Δ/p₀ in m/s: Δ = k_B·gapK, p₀ = ħ × 1.91 × 10¹⁰ m⁻¹. -/
noncomputable def landauVelocity : ℝ := 1.380649e-23 * gapK / (1.054571817e-34 * 1.91e10)

theorem landau_velocity_window : (57 : ℝ) < landauVelocity ∧ landauVelocity < 60 := by
  obtain ⟨h1, h2⟩ := roton_gap
  change (8.68 : ℝ) - 0.06 ≤ gapK at h1
  change gapK ≤ (8.68 : ℝ) + 0.06 at h2
  have hp : (0 : ℝ) < 1.054571817e-34 * 1.91e10 := by norm_num
  unfold landauVelocity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

end WikiPhysics.ListOfQuasiparticles
