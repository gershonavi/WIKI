import WikiPhysics.Basic

/-!
# List of accelerators in particle physics — counting neutrinos at LEP

* Experimental axiom: the number of light neutrino species from the Z line shape at LEP,
  N_ν = 2.9963 ± 0.0074 (Janot & Jadach, Phys. Lett. B 803, 135319, 2020, after correcting
  the luminosity of the 2006 combined analysis, which gave 2.9840 ± 0.0082). The bar is the
  stated 1σ uncertainty.
* Within: three generations, N_ν = 3.
* Excluded: two and four light neutrinos.
* Worked numbers: the Bevatron's antiproton threshold (6 m_p c²), fixed-target versus collider
  energy at the Tevatron, the synchrotron-radiation loss per turn at LEP, the proton cyclotron
  frequency in 1 T, and the LHC bending radius from the magnetic rigidity.
-/

namespace WikiPhysics.ListOfAccelerators

/-- Number of light neutrino species. -/
axiom Nnu : ℝ
axiom lep_line_shape : (pm 2.9963 0.0074).mem Nnu

theorem three_generations_within_error_bar : (pm 2.9963 0.0074).mem (3 : ℝ) := by
  constructor <;> norm_num

theorem two_neutrinos_excluded : ¬ (pm 2.9963 0.0074).mem (2 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

theorem four_neutrinos_excluded : ¬ (pm 2.9963 0.0074).mem (4 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

/-- The 2006 central value, 2.9840, lies outside the corrected 1σ bar. -/
theorem lep2006_central_outside : ¬ (pm 2.9963 0.0074).mem (2.9840 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

/-- Bevatron: producing an antiproton on a proton at rest needs kinetic energy 6 m_p c²,
between 5.62 and 5.64 GeV; the machine was built for 6.2 GeV. -/
theorem bevatron_threshold : (5.62 : ℚ) < 6 * 0.93827208816 ∧ 6 * (0.93827208816 : ℚ) < 5.64 ∧
    6 * (0.93827208816 : ℚ) < 6.2 := by
  norm_num

/-- Tevatron fixed target: √s = √(2 m E + 2 m²) for E = 980 GeV, between 42.9 and 43.0 GeV,
against 1960 GeV in collider mode. -/
theorem tevatron_fixed_target :
    (42.9 : ℝ) < Real.sqrt (2 * 0.93827208816 * 980 + 2 * 0.93827208816 ^ 2) ∧
    Real.sqrt (2 * 0.93827208816 * 980 + 2 * 0.93827208816 ^ 2) < (43.0 : ℝ) := by
  constructor
  · apply Real.lt_sqrt_of_sq_lt; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- LEP2: energy radiated per turn U₀ = 88.5 keV · E⁴/ρ (E in GeV, ρ in m), for 104 GeV and
ρ = 3026 m: between 3.4 and 3.5 GeV. -/
theorem lep_radiation : (3.4 : ℚ) < 88.5e-6 * 104 ^ 4 / 3026 ∧ (88.5e-6 : ℚ) * 104 ^ 4 / 3026 < 3.5 := by
  constructor <;> norm_num

/-- Proton cyclotron frequency in 1 T, eB/(2π m_p): between 15.2 and 15.3 MHz. -/
theorem cyclotron_frequency :
    15.2e6 < 1.602176634e-19 / (2 * Real.pi * 1.67262192e-27) ∧
    1.602176634e-19 / (2 * Real.pi * 1.67262192e-27) < (15.3e6 : ℝ) := by
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hpos : (0 : ℝ) < 2 * Real.pi * 1.67262192e-27 := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

/-- LHC: p [GeV/c] = 0.2998 B [T] ρ [m]; 6.8 TeV in 8.33 T dipoles needs ρ between 2722 and 2724 m. -/
theorem lhc_bending_radius : (2722 : ℚ) < 6800 / (0.299792458 * 8.33) ∧ (6800 : ℚ) / (0.299792458 * 8.33) < 2724 := by
  constructor <;> norm_num

end WikiPhysics.ListOfAccelerators
