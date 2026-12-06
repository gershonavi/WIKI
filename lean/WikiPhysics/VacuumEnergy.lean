import WikiPhysics.Basic

/-!
# Vacuum energy — the Casimir force between parallel plates

* Experimental axiom: Casimir force between parallel metallic plates at 0.5–3 μm
  (Bressi, Carugno, Onofrio, Ruoso, PRL 88, 041804 (2002)): P = k_C/d⁴ with
  k_C = (1.22 ± 0.18) × 10⁻²⁷ N m².
* Theory: change of the electromagnetic zero-point energy between ideal conductors,
  P = π²ħc/(240 d⁴): k_C = 1.300 × 10⁻²⁷ N m² — inside.
* Excluded: no vacuum energy (0) and a single scalar mode set (half the electromagnetic value).
* Worked numbers: pressure at 10 nm (~1.3 atm) and 1 μm; the observed dark-energy density
  ρ_Λ c² = 5.3 × 10⁻¹⁰ J/m³ from Ω_Λ = 0.685, H₀ = 67.4; the Planck-cut-off estimate 4.6 × 10¹¹³ J/m³;
  Hawking evaporation time of a solar-mass black hole ~2 × 10⁶⁷ years.
-/

namespace WikiPhysics.VacuumEnergy

/-- ħ (CODATA, exact from h): h/2π; we use the decimal value 1.054571817e-34. -/
def hbar : ℝ := 1.054571817e-34

/-- Bressi et al. 2002: k_C = 1.22 ± 0.18 × 10⁻²⁷ N m². -/
axiom kC : ℝ
axiom kC_measured : (pm 1.22e-27 0.18e-27).mem kC

theorem casimir_within_error_bar (pi_val : ℝ) (h1 : 3.1415 < pi_val) (h2 : pi_val < 3.1416) :
    (pm 1.22e-27 0.18e-27).mem (pi_val ^ 2 * hbar * c / 240) := by
  unfold hbar c; constructor
  · change (1.22e-27 : ℝ) - 0.18e-27 ≤ _; nlinarith
  · change _ ≤ (1.22e-27 : ℝ) + 0.18e-27; nlinarith

theorem no_vacuum_energy_excluded : ¬ (pm 1.22e-27 0.18e-27).mem 0 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem scalar_field_excluded (pi_val : ℝ) (h2 : pi_val < 3.1416) (h0 : 0 < pi_val) :
    ¬ (pm 1.22e-27 0.18e-27).mem (pi_val ^ 2 * hbar * c / 480) := by
  unfold hbar c
  have : pi_val ^ 2 < 3.1416 ^ 2 := by nlinarith
  rintro ⟨h1, _⟩
  change (1.22e-27 : ℝ) - 0.18e-27 ≤ _ at h1
  nlinarith

theorem pressure_10nm (pi_val : ℝ) (h1 : 3.1415 < pi_val) (h2 : pi_val < 3.1416) :
    1.29e5 < pi_val ^ 2 * hbar * c / (240 * (10e-9) ^ 4) ∧ pi_val ^ 2 * hbar * c / (240 * (10e-9) ^ 4) < 1.31e5 := by
  unfold hbar c
  have e : pi_val ^ 2 * 1.054571817e-34 * 299792458 / (240 * (10e-9 : ℝ) ^ 4) = (1.054571817e-34 * 299792458 / (240 * (10e-9 : ℝ) ^ 4)) * pi_val ^ 2 := by ring
  have q1 : (3.1415 : ℝ) ^ 2 < pi_val ^ 2 := by nlinarith
  have q2 : pi_val ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
  rw [e]; constructor <;> norm_num <;> nlinarith

/-- ρ_Λ c² = Ω_Λ · 3H₀²c²/(8πG), H₀ = 67.4 km/s/Mpc. -/
theorem dark_energy_density (pi_val : ℝ) (h1 : 3.1415 < pi_val) (h2 : pi_val < 3.1416) :
    5.2e-10 < 0.685 * 3 * (67.4e3 / 3.0856775814913673e22) ^ 2 * c ^ 2 / (8 * pi_val * 6.67430e-11) ∧
    0.685 * 3 * (67.4e3 / 3.0856775814913673e22) ^ 2 * c ^ 2 / (8 * pi_val * 6.67430e-11) < 5.3e-10 := by
  have hp : 0 < 8 * pi_val * 6.67430e-11 := by nlinarith
  unfold c; constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-- Planck-cut-off estimate E⁴/(ħc)³ with E = 1.22089 × 10¹⁹ GeV, ħc = 1.973269804 × 10⁻¹⁶ GeV m, in J/m³. -/
theorem planck_cutoff : 4.6e113 < (1.22089e19 : ℝ) ^ 4 / (1.973269804e-16) ^ 3 * 1.602176634e-10 ∧
    (1.22089e19 : ℝ) ^ 4 / (1.973269804e-16) ^ 3 * 1.602176634e-10 < 4.7e113 := by
  constructor <;> norm_num

theorem hawking_time (pi_val : ℝ) (h1 : 3.1415 < pi_val) (h2 : pi_val < 3.1416) :
    2.09e67 < 5120 * pi_val * 6.67430e-11 ^ 2 * 1.98892e30 ^ 3 / (hbar * c ^ 4) / 3.15576e7 ∧
    5120 * pi_val * 6.67430e-11 ^ 2 * 1.98892e30 ^ 3 / (hbar * c ^ 4) / 3.15576e7 < 2.10e67 := by
  unfold hbar c
  have e : 5120 * pi_val * (6.67430e-11 : ℝ) ^ 2 * 1.98892e30 ^ 3 / (1.054571817e-34 * 299792458 ^ 4) / 3.15576e7
      = (5120 * (6.67430e-11 : ℝ) ^ 2 * 1.98892e30 ^ 3 / (1.054571817e-34 * 299792458 ^ 4) / 3.15576e7) * pi_val := by ring
  rw [e]; constructor <;> norm_num <;> nlinarith

end WikiPhysics.VacuumEnergy
