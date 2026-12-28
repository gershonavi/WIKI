import WikiPhysics.Basic

/-!
# Molecular cloud — ענן מולקולרי

* `free_fall`: half of a Kepler period with semi-major axis R/2, squared, equals 3π/(32 G ρ).
* `jeans_scaling`: M_J ∝ ρ (c/√(Gρ))³, squared: M_J² ∝ c⁶/(G³ρ).
* `inefficiency`, `column`: numbers.
* `temperature_scales_with_distance`: in hydrostatic balance T = A M/R with M ∝ d², R ∝ d gives T ∝ d.

**Experimental axioms** (published uncertainties)
* the Bonnor–Ebert parameter of Barnard 68, 6.9 ± 0.2 (Alves, Lada & Lada, Nature 409 (2001) 159). `at_the_edge`: it exceeds the stability limit 6.451
  (theory, typed in) but by less than 0.7.
* ammonia rotation temperature of Barnard 68, 10.9 ± 0.8 K (arXiv:astro-ph/0303642). `cloud_at_125_pc_excluded`: the 16 K needed at 125 pc lie outside the bar;
  `cloud_at_85_pc_within_error_bar`: the scaled value 16·85/125 K lies inside. (The authors identify the rotation temperature with the kinetic one to about 0.1 K.)

**Not checked:** the isothermal sphere itself, turbulence, magnetic support, the CO conversion factor (a calibration).
-/

namespace WikiPhysics.MolecularCloud

noncomputable section

theorem free_fall (G M R ρ : ℝ) (hG : 0 < G) (hR : 0 < R) (hρ : 0 < ρ) (hM : M = 4 / 3 * Real.pi * R ^ 3 * ρ) :
    Real.pi ^ 2 * (R ^ 3 / (8 * G * M)) = 3 * Real.pi / (32 * G * ρ) := by
  have hp := Real.pi_pos
  have a := hG.ne'
  have b := hR.ne'
  have d := hρ.ne'
  have e := hp.ne'
  rw [hM]
  first | (field_simp; done) | (field_simp; ring1) | (field_simp; norm_num)

/-- x² = 1/(Gρ) -/
theorem jeans_scaling (c x G ρ : ℝ) (hG : G ≠ 0) (hρ : ρ ≠ 0) (hx : x ^ 2 = 1 / (G * ρ)) : (ρ * (c * x) ^ 3) ^ 2 = c ^ 6 / (G ^ 3 * ρ) := by
  have h : (ρ * (c * x) ^ 3) ^ 2 = ρ ^ 2 * c ^ 6 * (x ^ 2) ^ 3 := by ring
  rw [h, hx]
  first | (field_simp; done) | (field_simp; ring1)

theorem temperature_scales_with_distance (A a b d : ℝ) (hd : d ≠ 0) (hb : b ≠ 0) : A * (a * d ^ 2) / (b * d) = A * a / b * d := by
  first | (field_simp; done) | (field_simp; ring1)

theorem inefficiency : (1.2e9 / 5e6 : ℚ) = 240 := by norm_num

theorem column : (2e20 * 50 : ℚ) = 1e22 ∧ |(2 * 1e22 / 1.9e21 : ℚ) - 10.5| < 0.1 := by
  constructor
  · norm_num
  · rw [abs_lt]; constructor <;> norm_num

axiom xi_B68 : ℝ
axiom xi_B68_bar : (pm 6.9 0.2).mem xi_B68

theorem at_the_edge : (6.451 : ℝ) < xi_B68 ∧ xi_B68 < 6.451 + 0.7 := by
  obtain ⟨a, b⟩ := xi_B68_bar
  exact ⟨lt_of_lt_of_le (by norm_num) a, lt_of_le_of_lt b (by norm_num)⟩

axiom T_B68 : ℝ
/-- K -/
axiom T_B68_bar : (pm 10.9 0.8).mem T_B68

theorem cloud_at_125_pc_excluded : T_B68 < 16 := lt_of_le_of_lt T_B68_bar.2 (by norm_num)

theorem cloud_at_85_pc_within_error_bar : (pm 10.9 0.8).mem (16 * 85 / 125) := by constructor <;> norm_num

end

end WikiPhysics.MolecularCloud
