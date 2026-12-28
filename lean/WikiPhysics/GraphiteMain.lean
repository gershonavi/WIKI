import WikiPhysics.Basic

/-!
# Graphite — גרפיט

**Experimental axiom** (published uncertainty): cleavage energy of graphite between rotated layers, 0.37 ± 0.01 J/m²
(Wang et al., Nature Communications 6 (2015) 7853).
* `energy_per_atom`: with 2.6225 Å² per atom this is between 0.058 and 0.063 eV per atom; `weak_against_bond`: less than 1/70 of 5 eV.

* `density`: the hexagonal cell (a = 2.461 Å, c = 6.708 Å, four atoms) has density between 2.266 and 2.269 g/cm³;
  `density_outside_natural_range`: above the range 2.09–2.23 found for natural graphite (voids and defects).
* `bond_length`, `surface_area`, `bragg_angle`, `pencil`, `lithium_capacity`, `potassium`, `levitation`, `diamond_pressure`: worked examples.
* `alpha_carbon`, `head_on`: energy left after a head-on collision, from momentum and energy conservation; `collisions`: 115 collisions, with
  ln numbers given as rational bounds.

**Not checked:** the lattice constants (quoted without bars), the logarithmic mean ξ as an integral, band structure, thermal data.
-/

namespace WikiPhysics.GraphiteMain

noncomputable section

axiom Ecl : ℝ
/-- J/m² -/
axiom Ecl_bar : (pm 0.37 0.01).mem Ecl

theorem energy_per_atom : (0.058 : ℝ) < Ecl * 2.6225e-20 / e ∧ Ecl * 2.6225e-20 / e < (0.063 : ℝ) := by
  have a : (0.37 : ℝ) - 0.01 ≤ Ecl := Ecl_bar.1
  have b : Ecl ≤ (0.37 : ℝ) + 0.01 := Ecl_bar.2
  have he : (0 : ℝ) < e := by unfold e; norm_num
  constructor
  · rw [lt_div_iff₀ he]; unfold e; norm_num at a ⊢; linarith
  · rw [div_lt_iff₀ he]; unfold e; norm_num at b ⊢; linarith

theorem weak_against_bond : Ecl * 2.6225e-20 / e < 5 / 70 := lt_trans energy_per_atom.2 (by norm_num)

lemma sqrt3 : (1.73205 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 1.73206 := by
  constructor
  · exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- g/cm³, lengths in Å -/
def rho : ℝ := 4 * 12.011 * 1.66053907 / (Real.sqrt 3 / 2 * 2.461 ^ 2 * 6.708)

theorem density : (2.266 : ℝ) < rho ∧ rho < (2.269 : ℝ) := by
  obtain ⟨a, b⟩ := sqrt3
  have hp : 0 < Real.sqrt 3 / 2 * 2.461 ^ 2 * 6.708 := by positivity
  unfold rho
  constructor
  · rw [lt_div_iff₀ hp]; norm_num; linarith
  · rw [div_lt_iff₀ hp]; norm_num; linarith

theorem density_outside_natural_range : ∀ x : ℝ, 2.09 ≤ x → x ≤ 2.23 → 0.03 < rho - x := by
  intro x _ h; have := density.1; linarith

theorem bond_length : (1.42 : ℝ) < 2.461 / Real.sqrt 3 ∧ 2.461 / Real.sqrt 3 < 1.422 := by
  obtain ⟨a, b⟩ := sqrt3
  have hp : 0 < Real.sqrt 3 := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; linarith

theorem surface_area : |5.245e-20 / (12.011 * 1.66053907e-24) - (2630 : ℝ)| < 1 := by rw [abs_lt]; constructor <;> norm_num

theorem bragg_angle : |1.5406 / 6.708 - (0.2297 : ℝ)| < 0.0001 := by rw [abs_lt]; constructor <;> norm_num

theorem pencil : |1e-6 / (5e-4 * 2267) / 3.354e-10 - (2630 : ℝ)| < 1 := by rw [abs_lt]; constructor <;> norm_num

theorem lithium_capacity : |NA * e / 3.6 / (6 * 12.011) - (371.9 : ℝ)| < 0.1 := by
  unfold NA e; rw [abs_lt]; constructor <;> norm_num

theorem potassium : |39.10 / (39.10 + 8 * 12.011) - (0.289 : ℝ)| < 0.001 := by rw [abs_lt]; constructor <;> norm_num

theorem levitation : |4 * 3.14159e-7 * 2200 * 9.81 / 4.5e-4 - (60.3 : ℝ)| < 0.1 := by rw [abs_lt]; constructor <;> norm_num

theorem diamond_pressure : |2900 / ((12.011 / 2.267 - 12.011 / 3.515) * 1e-6) - (1.54e9 : ℝ)| < 0.01e9 := by
  rw [abs_lt]; constructor <;> norm_num

/-- head-on elastic collision of mass 1 with mass A at rest: v' = −(A−1)/(A+1) v solves both conservation laws -/
theorem head_on (A v : ℝ) (hA : 0 < A) :
    let v1 := -(A - 1) / (A + 1) * v
    let v2 := 2 / (A + 1) * v
    v1 + A * v2 = v ∧ v1 ^ 2 + A * v2 ^ 2 = v ^ 2 := by
  have h : A + 1 ≠ 0 := by linarith
  constructor
  · field_simp; ring
  · field_simp; ring

theorem alpha_carbon : |((12 - 1) / (12 + 1) : ℝ) ^ 2 - 0.716| < 0.0001 := by rw [abs_lt]; constructor <;> norm_num

theorem collisions : |18.186 / 0.15777 - (115.3 : ℝ)| < 0.1 := by rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.GraphiteMain
