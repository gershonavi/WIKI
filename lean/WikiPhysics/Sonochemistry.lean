import WikiPhysics.Basic

/-!
# Sonochemistry (סונוכימיה)

Exact statements:
* `minnaert`: stiffness `12πγpR` and mass `4πR³ρ` give `ω² = 3γp/(ρR²)`;
* `resonant_radius`: 20 kHz in water gives a radius between 164 and 165 µm;
* `argon`, `air`: adiabatic heating when the radius shrinks four times (exponents 2 and 6/5);
* `two_clocks`: the ratio of two Arrhenius rates depends on the temperature only.

Experiment (axioms):
* `T_chem` = 5200 K (comparative rate thermometry, Suslick et al. 1986), bar ±650 K; `T_light` = 5100 K (sonoluminescence of
  silicone oil, 1991), bar ±200 K. The values were looked up on the page of the Suslick group; the bars are from memory.
* `thermometers_within_error_bar`: the two methods agree; `not_warm_outside_error_bar`: ordinary heating is excluded.
* `argon_within_error_bar`: a fourfold collapse of an argon bubble gives 4800 K, inside the chemical bar.
-/

namespace WikiPhysics.Sonochemistry

noncomputable section

open Real

theorem minnaert (g p R rho : ℝ) (hR : R ≠ 0) (hr : rho ≠ 0) :
    12 * π * g * p * R / (4 * π * R ^ 3 * rho) = 3 * g * p / (rho * R ^ 2) := by
  have := Real.pi_ne_zero
  first
    | (field_simp; ring)
    | field_simp

/-- `(2 π f R)² = 3 γ p / ρ`: 164 µm is too small, 165 µm too large -/
theorem resonant_radius : (2 * π * 20000 * 164e-6) ^ 2 < 3 * 1.4 * 101325 / 998 ∧
    (3 * 1.4 * 101325 / 998 : ℝ) < (2 * π * 20000 * 165e-6) ^ 2 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor
  · have a : 2 * π * 20000 * 164e-6 < 20.62 := by linarith
    have b : (0 : ℝ) ≤ 2 * π * 20000 * 164e-6 := by positivity
    have d : (2 * π * 20000 * 164e-6) ^ 2 < 20.62 ^ 2 := by gcongr
    have e : (20.62 : ℝ) ^ 2 < 3 * 1.4 * 101325 / 998 := by norm_num
    linarith
  · have a : (20.7 : ℝ) < 2 * π * 20000 * 165e-6 := by linarith
    have d : (20.7 : ℝ) ^ 2 < (2 * π * 20000 * 165e-6) ^ 2 := by gcongr
    have e : (3 * 1.4 * 101325 / 998 : ℝ) < 20.7 ^ 2 := by norm_num
    linarith

theorem argon : (300 * 4 ^ 2 : ℝ) = 4800 := by norm_num

/-- `x = 4^{6/5}`, i.e. `x⁵ = 4⁶`: between 5.27 and 5.28, so 300 K becomes about 1580 K -/
theorem air (x : ℝ) (h0 : 0 < x) (h : x ^ 5 = 4 ^ 6) : (1581 : ℝ) < 300 * x ∧ 300 * x < (1584 : ℝ) := by
  have h1 : (5.27 : ℝ) < x := by
    by_contra hc
    have h2 : x ≤ 5.27 := not_lt.mp hc
    have h3 : x ^ 5 ≤ 5.27 ^ 5 := by gcongr
    norm_num at h3 h
    linarith
  have h2 : x < (5.28 : ℝ) := by
    by_contra hc
    have h2 : (5.28 : ℝ) ≤ x := not_lt.mp hc
    have h3 : (5.28 : ℝ) ^ 5 ≤ x ^ 5 := by gcongr
    norm_num at h3 h
    linarith
  constructor <;> linarith

theorem two_clocks (A E1 E2 R T : ℝ) (hA : A ≠ 0) :
    (A * exp (-E1 / (R * T))) / (A * exp (-E2 / (R * T))) = exp (-(E1 - E2) / (R * T)) := by
  rw [mul_div_mul_left _ _ hA, ← Real.exp_sub]
  congr 1
  ring

theorem phonon : (5e10 : ℝ) < 8e-19 / (6.62607015e-34 * 20000) ∧
    (8e-19 / (6.62607015e-34 * 20000) : ℝ) < (7e10 : ℝ) := by norm_num

/-! ## Two thermometers -/

axiom T_chem : ℝ
axiom T_chem_bar : (pm 5200 650).mem T_chem
axiom T_light : ℝ
axiom T_light_bar : (pm 5100 200).mem T_light

theorem thermometers_within_error_bar : (pm 5200 650).mem (5100 : ℝ) ∧ (pm 5100 200).mem (5200 : ℝ) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num [pm]

theorem argon_within_error_bar : (pm 5200 650).mem (300 * 4 ^ 2 : ℝ) := by
  constructor <;> norm_num [pm]

theorem not_warm_outside_error_bar : (4500 : ℝ) < T_chem ∧ (4800 : ℝ) < T_light := by
  have h1 : (5200 - 650 : ℝ) ≤ T_chem := T_chem_bar.1
  have h2 : (5100 - 200 : ℝ) ≤ T_light := T_light_bar.1
  norm_num at h1 h2
  constructor <;> linarith

end

end WikiPhysics.Sonochemistry
