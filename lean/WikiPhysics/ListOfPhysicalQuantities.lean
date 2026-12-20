import WikiPhysics.Basic

/-!
# List of physical quantities — the viscosity of water, the reference of viscometry

* Experimental axiom: the dynamic viscosity of water at 20 °C and 101.325 kPa,
  η = 1.0016 mPa·s with an estimated relative uncertainty of 0.17 % (95 % confidence), the
  internationally recommended reference value of ISO/TR 3666:1998. The bar is ±0.0017 mPa·s.
* Within: Swindells, Coe & Godfrey (NBS, 1952), 1.0019 mPa·s (the former reference value, on the
  older temperature scale), and the old rule of thumb "water has a viscosity of one centipoise",
  1.0000 mPa·s, which lies just inside the lower edge (0.9999).
* Excluded: Bingham & Jackson's 1918 evaluation, 1.005 cP; and the viscosity at 25 °C,
  1.0016 × 0.8885 = 0.8899 mPa·s (ISO viscosity ratio), which shows that a viscosity is
  meaningless without its temperature.
* Kinematic viscosity: ν = η/ρ with ρ(20 °C) = 0.9982067 g/cm³ lies between 1.0016 and 1.0052 mm²/s
  for every value in the bar (ISO: 1.0034 mm²/s).
* Reynolds number Re = ρvD/η for water at 0.2 m/s in a 1 cm pipe lies between 1989 and 1997:
  below 2000 for every value in the bar.
-/

namespace WikiPhysics.ListOfPhysicalQuantities

/-- Dynamic viscosity of water at 20 °C, in mPa·s. -/
axiom eta20 : ℝ
axiom iso3666 : (pm 1.0016 0.0017).mem eta20

theorem swindells1952_within_error_bar : (pm 1.0016 0.0017).mem (1.0019 : ℝ) := by
  constructor <;> norm_num

theorem one_centipoise_within_error_bar : (pm 1.0016 0.0017).mem (1 : ℝ) := by
  constructor <;> norm_num

theorem bingham_jackson_excluded : ¬ (pm 1.0016 0.0017).mem (1.005 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

theorem at25C_excluded : ¬ (pm 1.0016 0.0017).mem ((1.0016 : ℝ) * 0.8885) := by
  rintro ⟨h, _⟩; norm_num at h

/-- Kinematic viscosity in mm²/s (η in mPa·s divided by ρ in g/cm³). -/
noncomputable def nu20 : ℝ := eta20 / 0.9982067

theorem kinematic_window : (1.0016 : ℝ) < nu20 ∧ nu20 < 1.0052 := by
  obtain ⟨h1, h2⟩ := iso3666
  change (1.0016 : ℝ) - 0.0017 ≤ eta20 at h1
  change eta20 ≤ (1.0016 : ℝ) + 0.0017 at h2
  have hr : (0 : ℝ) < 0.9982067 := by norm_num
  unfold nu20
  constructor
  · rw [lt_div_iff₀ hr]; linarith
  · rw [div_lt_iff₀ hr]; linarith

/-- Reynolds number ρvD/η with ρ = 998.2067 kg/m³, v = 0.2 m/s, D = 0.01 m and η in mPa·s
(so the denominator is η × 10⁻³ Pa·s). -/
noncomputable def reynolds : ℝ := 998.2067 * 0.2 * 0.01 / (eta20 * 0.001)

theorem reynolds_window : (1989 : ℝ) < reynolds ∧ reynolds < 1997 := by
  obtain ⟨h1, h2⟩ := iso3666
  change (1.0016 : ℝ) - 0.0017 ≤ eta20 at h1
  change eta20 ≤ (1.0016 : ℝ) + 0.0017 at h2
  have hd : (0 : ℝ) < eta20 * 0.001 := by nlinarith
  unfold reynolds
  constructor
  · rw [lt_div_iff₀ hd]; nlinarith
  · rw [div_lt_iff₀ hd]; nlinarith

theorem laminar : reynolds < 2000 := by linarith [reynolds_window.2]

end WikiPhysics.ListOfPhysicalQuantities
