import WikiPhysics.Basic

/-!
# Porous medium — תווך נקבובי

**Experimental axiom (published bar).** `rcp`: packing fraction of vibrated random close packing of steel balls,
0.6366 ± 0.0005 (Scott & Kilgour 1969).
* `random_packing_between`: its porosity lies strictly between that of the densest packing, 1 − π/√18, and that of the
  simple cubic packing, 1 − π/6; hence `cubic_outside_error_bar` and `densest_outside_error_bar`.

Derivation checks:
* `kozeny_carman`: with R = φd/(3(1−φ)), φR²/(8τ²) = φ³d²/(72τ²(1−φ)²); `kozeny_constant`: 72·2.5 = 180;
* `ergun_equal`: the two Ergun terms are equal when ρqd/μ = 150(1−φ)/1.75;
* `murray_flow`: the cost aQ²r⁻⁴ + br² is stationary when 2aQ² = b r⁶; `murray_split`: 0.794³ ≈ 1/2;
* `cubic_porosity`, `surface_ratio`.
Numbers: specific surface, permeability and flux of the sand example, capillary pressure and height, effective stress,
Bruggeman and Archie examples.

**Not checked:** Darcy's law itself, the capillary-bundle model as a description of real sand (the factor 180 is an
empirical calibration, as are 150 and 1.75), and the numerical flow field of the figure.
-/

namespace WikiPhysics.PorousMedium

open Real

noncomputable section

axiom rcp : ℝ
axiom rcp_bar : (pm 0.6366 0.0005).mem rcp

theorem sqrt18 : 4.2426 < Real.sqrt 18 ∧ Real.sqrt 18 < 4.2427 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem packings : 0.523 < π / 6 ∧ π / 6 < 0.524 ∧ 0.740 < π / Real.sqrt 18 ∧ π / Real.sqrt 18 < 0.741 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  obtain ⟨s1, s2⟩ := sqrt18
  have hs : 0 < Real.sqrt 18 := by linarith
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · rw [lt_div_iff₀ hs]; linarith
  · rw [div_lt_iff₀ hs]; linarith

theorem random_packing_between : 1 - π / Real.sqrt 18 < 1 - rcp ∧ 1 - rcp < 1 - π / 6 := by
  obtain ⟨a, b⟩ := rcp_bar
  obtain ⟨p1, p2, p3, p4⟩ := packings
  constructor <;> linarith

theorem cubic_outside_error_bar : π / 6 < rcp - 0.1 := by
  obtain ⟨a, b⟩ := rcp_bar
  obtain ⟨p1, p2, p3, p4⟩ := packings
  linarith

theorem densest_outside_error_bar : rcp + 0.1 < π / Real.sqrt 18 := by
  obtain ⟨a, b⟩ := rcp_bar
  obtain ⟨p1, p2, p3, p4⟩ := packings
  linarith

theorem cubic_porosity (d : ℝ) (hd : d ≠ 0) : (π * d ^ 3 / 6) / d ^ 3 = π / 6 := by
  have h : d ^ 3 ≠ 0 := pow_ne_zero 3 hd
  rw [div_eq_iff h]; ring

theorem surface_ratio (d : ℝ) (hd : d ≠ 0) : (π * d ^ 2) / (π * d ^ 3 / 6) = 6 / d := by
  have hp := Real.pi_pos.ne'
  rw [div_eq_div_iff (by positivity) hd]; ring

theorem kozeny_carman (φ d τ : ℝ) (h1 : 1 - φ ≠ 0) (hτ : τ ≠ 0) :
    φ * (φ * d / (3 * (1 - φ))) ^ 2 / (8 * τ ^ 2) = φ ^ 3 * d ^ 2 / (72 * τ ^ 2 * (1 - φ) ^ 2) := by
  rw [div_pow, mul_div_assoc', div_div, div_eq_div_iff (by positivity) (by positivity)]
  ring

theorem kozeny_constant : (72 : ℝ) * 2.5 = 180 := by norm_num

theorem ergun_equal (μ ρ q d φ : ℝ) (hd : d ≠ 0) (hφ : φ ≠ 0) (hμ : μ ≠ 0)
    (h : ρ * q * d / μ = 150 * (1 - φ) / 1.75) :
    1.75 * (ρ * (1 - φ) / (φ ^ 3 * d)) * q ^ 2 = 150 * (μ * (1 - φ) ^ 2 / (φ ^ 3 * d ^ 2)) * q := by
  have h2 : 1.75 * (ρ * q * d) = 150 * (1 - φ) * μ := by
    rw [div_eq_div_iff hμ (by norm_num)] at h
    linarith
  have hx : φ ^ 3 * d ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 3 hφ) (pow_ne_zero 2 hd)
  have e1 : 1.75 * (ρ * (1 - φ) / (φ ^ 3 * d)) * q ^ 2 = 1.75 * (ρ * q * d) * ((1 - φ) * q) / (φ ^ 3 * d ^ 2) := by
    first | (field_simp; ring) | field_simp
  have e2 : 150 * (μ * (1 - φ) ^ 2 / (φ ^ 3 * d ^ 2)) * q
      = 150 * (1 - φ) * μ * ((1 - φ) * q) / (φ ^ 3 * d ^ 2) := by ring
  rw [e1, e2, h2]

/-- Stationarity of the cost, multiplied by r⁵: `−4aQ² + 2b r⁶ = 0`. -/
theorem murray_flow (a b Q r : ℝ) (h : -4 * a * Q ^ 2 + 2 * b * r ^ 6 = 0) : 2 * a * Q ^ 2 = b * (r ^ 3) ^ 2 := by
  have e : (r ^ 3) ^ 2 = r ^ 6 := by ring
  rw [e]; linarith

theorem murray_split : (0.793 : ℝ) ^ 3 < 1 / 2 ∧ (1 / 2 : ℝ) < 0.794 ^ 3 := by constructor <;> norm_num

/-! ## Worked numbers -/

theorem sand_surface : (6 : ℝ) * (1 - 0.36) / 2e-4 = 19200 := by norm_num

theorem sand_permeability :
    2.53e-11 < (0.36 : ℝ) ^ 3 * (2e-4) ^ 2 / (180 * (1 - 0.36) ^ 2) ∧
    (0.36 : ℝ) ^ 3 * (2e-4) ^ 2 / (180 * (1 - 0.36) ^ 2) < 2.54e-11 ∧
    21 < 2.531e-11 * 1000 * 9.81 / 1e-3 * (86400 : ℝ) ∧ 2.531e-11 * 1000 * 9.81 / 1e-3 * (86400 : ℝ) < 22 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem ergun_example :
    0.051 < 150 * (1 - 0.4) / 1.75 * 1e-6 / (1e-3 : ℝ) ∧ 150 * (1 - 0.4) / 1.75 * 1e-6 / (1e-3 : ℝ) < 0.052 := by
  constructor <;> norm_num

theorem capillary_example :
    (2 : ℝ) * 0.072 / 5e-5 = 2880 ∧ 0.29 < (2880 : ℝ) / (1000 * 9.81) ∧ (2880 : ℝ) / (1000 * 9.81) < 0.30 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem effective_stress :
    (2000 : ℝ) * 9.81 * 10 = 196200 ∧ (1000 : ℝ) * 9.81 * 10 = 98100 ∧ (196200 : ℝ) - 98100 = 98100 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- Bruggeman: (0.4^{3/2})² = 0.4³ lies between 0.25² and 0.26²; Archie: 1/0.2² = 25. -/
theorem transport_examples : (0.25 : ℝ) ^ 2 < 0.4 ^ 3 ∧ (0.4 : ℝ) ^ 3 < 0.26 ^ 2 ∧ 1 / (0.2 : ℝ) ^ 2 = 25 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

end

end WikiPhysics.PorousMedium
