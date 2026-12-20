import WikiPhysics.Basic

/-!
# List of experiments in physics — the Franck–Hertz experiment

* Experimental axiom: the energy that electrons lose to mercury atoms in the Franck–Hertz
  experiment (1914), 4.9 ± 0.1 eV. The ± 0.1 eV is the precision usually quoted for the 1914
  result (the spacing of the current minima), not a modern statistical error.
* Within: the energy of the mercury resonance line at 253.652 nm, hc/λ = 4.888 eV — the
  photons that Franck and Hertz also saw emitted from the tube.
* Excluded: the ionization energy of mercury, 10.4375 eV (Franck and Hertz first thought
  the 4.9 V steps were ionization), and the next singlet excitation, 6.70 eV (184.9 nm).
* Worked numbers: Torricelli's 760 mm of mercury, the force on the Magdeburg hemispheres,
  and Fizeau's 1849 toothed-wheel value of the speed of light.
-/

namespace WikiPhysics.ListOfExperimentsInPhysics

/-- Energy lost per inelastic collision with a mercury atom, in eV. -/
axiom eLoss : ℝ
axiom franck_hertz_1914 : (pm 4.9 0.1).mem eLoss

/-- The mercury 253.652 nm line: hc/λ with hc = 1239.84198 eV·nm. -/
def lineEnergy : ℚ := 1239.84198 / 253.652

theorem resonance_line_within_error_bar : (pm 4.9 0.1).mem ((lineEnergy : ℚ) : ℝ) := by
  unfold lineEnergy; constructor <;> push_cast <;> norm_num

theorem line_energy_value : (4.88 : ℚ) < lineEnergy ∧ lineEnergy < 4.89 := by
  unfold lineEnergy; constructor <;> norm_num

theorem ionization_excluded : ¬ (pm 4.9 0.1).mem (10.4375 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

theorem singlet_excluded : ¬ (pm 4.9 0.1).mem ((1239.84198 : ℝ) / 184.95) := by
  rintro ⟨_, h⟩; norm_num at h

/-- Torricelli: 0.760 m of mercury (13595.1 kg/m³) under g = 9.80665 m/s² weighs between
101.32 and 101.33 kPa per square metre. -/
theorem torricelli : (101320 : ℚ) < 13595.1 * 9.80665 * 0.760 ∧ (13595.1 : ℚ) * 9.80665 * 0.760 < 101330 := by
  constructor <;> norm_num

/-- Magdeburg: atmospheric pressure on a disc of radius 0.25 m pushes with p π r²,
between 19.8 and 20.0 kN. -/
theorem magdeburg : 19800 < 101325 * Real.pi * 0.25 ^ 2 ∧ 101325 * Real.pi * 0.25 ^ 2 < (20000 : ℝ) := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  constructor <;> nlinarith

/-- Fizeau 1849: c = 4 N f L with 720 teeth, 12.6 turns per second and L = 8633 m:
between 3.13 and 3.14 × 10⁸ m/s. -/
theorem fizeau : (3.13e8 : ℚ) < 4 * 720 * 12.6 * 8633 ∧ (4 : ℚ) * 720 * 12.6 * 8633 < 3.14e8 := by
  constructor <;> norm_num

end WikiPhysics.ListOfExperimentsInPhysics
