import Mathlib

/-!
# Bismuth germanate — גרמנט ביסמות

* `density_within_error_bar`: the X-ray cell edge and the atomic masses give 7.11 to 7.13 g/cm³, inside the bar
  of the tabulated density.
* `bismuth_mass_fraction`, `atoms_in_cell`, `oxygen_balance`.
* `pair_efficiency`: from 0.853 < 1 - e^{-1.92} and 1 - e^{-0.68} < 0.4955 (`stop_bgo`, `stop_nai`) the pair ratio
  exceeds 2.9.
* `escape`: cos θ_c = √(1 - 1/2.15²) gives an escape fraction of 5.7 % to 5.8 %.
* `alpha_rate`: the measured half-life of Bi-209 gives 0.17 to 0.22 decays per day and gram.
* `stable_excluded`: the half-life is finite, below 2.2e19 years.

Experimental axioms (published values, looked up).
* Density 7.13 g/cm³; the bar ± 0.02 is ours.
* Half-life of Bi-209, (1.9 ± 0.2)e19 years, published 2003.
The attenuation coefficients 0.96 and 0.34 per cm, the cell edge and the light yield are inputs.
* Density 7.13 and lattice constants were looked up (arXiv:1001.5461, 7.13; English Wikipedia, 7.12).
* Third experimental axiom: half-life of Bi-209 from the 2012 measurement, (2.01 ± 0.08)e19 years (arXiv:1110.3138, published error). `halflives_agree`: the two intervals overlap. `events_within_error_bar`: 889.09 g, 374.6 h, efficiency 0.87 give between 2199 − 66 and 2199 + 66 events.
* `sillenite_density`, `compton_edge`, `first_photon`, `half_wave`: worked numbers. `quenching`: τ = 1/(k_r + k_nr) and η = k_r τ.
-/

namespace WikiPhysics.BismuthGermanate

noncomputable section

open Real

def NA : ℝ := 6.02214076e23
/-- molar mass of Bi₄Ge₃O₁₂ in g -/
def M : ℝ := 4 * 208.9804 + 3 * 72.630 + 12 * 15.999

/-- density from the cell edge 1.0513 nm with four formula units -/
def rhoX : ℝ := 4 * M / (NA * (1.0513e-7) ^ 3)

theorem density_from_cell : (7.11 : ℝ) < rhoX ∧ rhoX < (7.13 : ℝ) := by
  unfold rhoX M NA; constructor <;> norm_num

axiom rho : ℝ
/-- tabulated density in g/cm³; our bar -/
axiom rho_bar : |rho - 7.13| ≤ 0.02

theorem density_within_error_bar : |rhoX - 7.13| ≤ 0.02 := by
  obtain ⟨l, u⟩ := density_from_cell
  rw [abs_le]; constructor <;> linarith

theorem density_agrees : |rhoX - rho| < 0.04 := by
  obtain ⟨l, u⟩ := density_from_cell
  have b := abs_le.mp rho_bar
  rw [abs_lt]; constructor <;> linarith [b.1, b.2]

theorem bismuth_mass_fraction : (0.67 : ℝ) < 4 * 208.9804 / M ∧ 4 * 208.9804 / M < (0.68 : ℝ) := by
  unfold M; constructor <;> norm_num

theorem atoms_in_cell : 4 * (4 + 3 + 12) = 76 := by norm_num

theorem oxygen_balance : 2 * 3 + 3 * 2 = 12 := by norm_num

/-- e^{-1.92} < 0.1469, from e² > 2.7182² and e^{-0.08} ≥ 0.99⁸ -/
theorem stop_bgo : (0.853 : ℝ) < 1 - Real.exp (-1.92) := by
  have h1 : (2.7182 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have b : (0.99 : ℝ) ≤ Real.exp (-0.01) := by
    have := Real.add_one_le_exp (-0.01 : ℝ); linarith
  have p1 : (2.7182 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
  have p2 : (0.99 : ℝ) ^ 8 ≤ Real.exp (-0.01) ^ 8 := pow_le_pow_left₀ (by norm_num) b 8
  have e : Real.exp 1.92 = Real.exp 1 ^ 2 * Real.exp (-0.01) ^ 8 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have h5 : (6.81 : ℝ) < Real.exp 1.92 := by
    rw [e]
    calc (6.81 : ℝ) < 2.7182 ^ 2 * 0.99 ^ 8 := by norm_num
      _ ≤ Real.exp 1 ^ 2 * Real.exp (-0.01) ^ 8 :=
        mul_le_mul p1 p2 (by norm_num) (by positivity)
  rw [Real.exp_neg]
  have h6 : (Real.exp 1.92)⁻¹ < (6.81 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) h5
  have h7 : (6.81 : ℝ)⁻¹ ≤ 0.1469 := by norm_num
  linarith

/-- e^{-0.68} ≥ 0.99⁶⁸ > 0.5045 -/
theorem stop_nai : 1 - Real.exp (-0.68) < (0.4955 : ℝ) := by
  have b : (0.99 : ℝ) ≤ Real.exp (-0.01) := by
    have := Real.add_one_le_exp (-0.01 : ℝ); linarith
  have e : Real.exp (-0.68) = Real.exp (-0.01) ^ 68 := by
    rw [← Real.exp_nat_mul]; norm_num
  have p : (0.99 : ℝ) ^ 68 ≤ Real.exp (-0.01) ^ 68 := pow_le_pow_left₀ (by norm_num) b 68
  have q : (0.5045 : ℝ) < 0.99 ^ 68 := by norm_num
  rw [e]; linarith

theorem pair_efficiency (x y : ℝ) (hx : 0.852 < x) (hy0 : 0 < y) (hy : y < 0.4955) :
    2.9 < x ^ 2 / y ^ 2 := by
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

theorem escape : (0.057 : ℝ) < (1 - Real.sqrt (1 - 1 / 2.15 ^ 2)) / 2 ∧
    (1 - Real.sqrt (1 - 1 / 2.15 ^ 2)) / 2 < (0.058 : ℝ) := by
  have l : (0.8850 : ℝ) < Real.sqrt (1 - 1 / 2.15 ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have u : Real.sqrt (1 - 1 / 2.15 ^ 2) < (0.8854 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

axiom Tbi : ℝ
/-- half-life of Bi-209 in years; published bar -/
axiom Tbi_bar : |Tbi - 1.9e19| ≤ 0.2e19

/-- decays per day in one gram of the crystal -/
def rate : ℝ := Real.log 2 * (4 * NA / M) / (Tbi * 365.25)

theorem alpha_rate : (0.17 : ℝ) < rate ∧ rate < (0.22 : ℝ) := by
  have b := abs_le.mp Tbi_bar
  have l : (1.7e19 : ℝ) ≤ Tbi := by linarith [b.1]
  have u : Tbi ≤ (2.1e19 : ℝ) := by linarith [b.2]
  have a1 := Real.log_two_gt_d9
  have a2 := Real.log_two_lt_d9
  have n1 : (1.933e21 : ℝ) < 4 * NA / M := by unfold NA M; norm_num
  have n2 : 4 * NA / M < (1.934e21 : ℝ) := by unfold NA M; norm_num
  have q : 0 < Tbi := by linarith
  have p : 0 < Tbi * 365.25 := by positivity
  have m1 : (0.693 : ℝ) * 1.933e21 < Real.log 2 * (4 * NA / M) := by
    apply mul_lt_mul'' _ n1 (by norm_num) (by norm_num); linarith
  have m2 : Real.log 2 * (4 * NA / M) < (0.694 : ℝ) * 1.934e21 := by
    apply mul_lt_mul'' _ n2 _ _
    · linarith
    · linarith
    · linarith
  unfold rate
  constructor
  · rw [lt_div_iff₀ p]; linarith
  · rw [div_lt_iff₀ p]; linarith

theorem stable_excluded : Tbi < (2.2e19 : ℝ) := by
  have b := abs_le.mp Tbi_bar
  linarith [b.2]

theorem crystal_depth : (21 : ℝ) < 24 / 1.12 ∧ (24 : ℝ) / 1.12 < 22 := by constructor <;> norm_num

axiom Tbi2 : ℝ
axiom Tbi2_bar : |Tbi2 - 2.01e19| ≤ 0.08e19

theorem halflives_agree : |Tbi2 - 1.9e19| ≤ 0.2e19 := by
  have h := abs_le.mp Tbi2_bar
  rw [abs_le]; constructor <;> linarith [h.1, h.2]

/-- expected number of observed decays at the central half-life -/
def events : ℝ := Real.log 2 * (889.09 * (4 * NA / M)) / 2.01e19 * (374.6 / 8766) * 0.87

theorem events_within_error_bar : |events - 2199| ≤ 66 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have e : events = Real.log 2 * ((889.09 * (4 * NA / M)) / 2.01e19 * (374.6 / 8766) * 0.87) := by unfold events; ring
  have a : (3160 : ℝ) < (889.09 * (4 * NA / M)) / 2.01e19 * (374.6 / 8766) * 0.87 := by unfold NA M; norm_num
  have b : (889.09 * (4 * NA / M)) / 2.01e19 * (374.6 / 8766) * 0.87 < (3200 : ℝ) := by unfold NA M; norm_num
  rw [e, abs_le]
  constructor <;> nlinarith

theorem sillenite_density : |(2 * (12 * 208.9804 + 72.630 + 20 * 15.999) / (6.02214076e23 * (1.01454e-7) ^ 3) : ℝ) - 9.22| < 0.01 := by
  rw [abs_lt]; constructor <;> norm_num

theorem compton_edge : |(662 - 662 / (1 + 2 * 662 / 511) : ℝ) - 478| < 1 := by rw [abs_lt]; constructor <;> norm_num

theorem first_photon : |(300 / (0.511 * 8500 * 0.16) : ℝ) - 0.43| < 0.01 ∧ |(40 / (3 * 0.511 * 8500 * 0.16) : ℝ) - 0.019| < 0.001 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

theorem half_wave : |(633e-9 / (2 * 2.54 ^ 3 * 3.3e-12) : ℝ) - 5850| < 30 := by rw [abs_lt]; constructor <;> norm_num

theorem quenching (kr kn : ℝ) (h : kr + kn ≠ 0) : kr * (1 / (kr + kn)) = kr / (kr + kn) := by ring

end

end WikiPhysics.BismuthGermanate
