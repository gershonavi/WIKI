import WikiPhysics.Basic

/-!
# Glass bottle — water hammer, cavitation and the pressure of a carbonated drink

* Experimental axiom: speed of sound in distilled water at 20 °C, 1482.66 m/s, with the
  authors' stated accuracy of 1 part in 30 000 (± 0.05 m/s) (Greenspan & Tschiegg, J. Res.
  NBS 59, 249 (1957)).
* Within (consistency — the polynomial is their fit to the same data): their fifth-degree
  polynomial c(t) = 1402.736 + 5.03358 t − 0.0579506 t² + 3.31636×10⁻⁴ t³ − 1.45262×10⁻⁶ t⁴
  + 3.0449×10⁻⁹ t⁵ at t = 20 °C gives 1482.658.
* Excluded: Newton–Laplace with a rounded bulk modulus, √(2.2 GPa / 998.2 kg m⁻³) = 1484.6 —
  at this precision one needs the adiabatic modulus to four figures; the rounded table value
  1481 m/s; sea water (1522 m/s).
* Calculations: the Joukowsky water-hammer pressure ρcΔv for Δv = 1 m/s (1.48 MPa); the
  downward acceleration that makes 20 cm of water cavitate at the base, p_atm/(ρh)
  (51–52 g); the hoop stress pr/t of a carbonated bottle at 0.3 MPa gauge (3.6 MPa); the
  sound round trip in a 20 cm column (269–270 μs).
-/

namespace WikiPhysics.GlassBottle

axiom cWater20 : ℝ
axiom greenspan_tschiegg_1957 : (pm 1482.66 0.05).mem cWater20

noncomputable def poly (t : ℝ) : ℝ :=
  1402.736 + 5.03358 * t - 0.0579506 * t ^ 2 + 3.31636e-4 * t ^ 3 - 1.45262e-6 * t ^ 4 + 3.0449e-9 * t ^ 5

theorem polynomial_within_error_bar : (pm 1482.66 0.05).mem (poly 20) := by
  unfold poly; constructor <;> norm_num

theorem newton_laplace_rounded_excluded :
    ¬ (pm 1482.66 0.05).mem (Real.sqrt (2.2e9 / 998.2)) := by
  have h := Real.sqrt_lt_sqrt (by norm_num) (show (1484 : ℝ) ^ 2 < 2.2e9 / 998.2 by norm_num)
  rw [Real.sqrt_sq (by norm_num)] at h
  rintro ⟨_, h2⟩; norm_num at h2; linarith

theorem rounded_table_excluded : ¬ (pm 1482.66 0.05).mem (1481 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

theorem sea_water_excluded : ¬ (pm 1482.66 0.05).mem (1522 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

theorem joukowsky_pressure : (1000 : ℝ) * 1482.66 * 1 = 1482660 := by norm_num

theorem cavitation_acceleration_g :
    (51 : ℝ) < 101325 / (1000 * 0.2) / 9.80665 ∧ (101325 : ℝ) / (1000 * 0.2) / 9.80665 < 52 := by
  constructor <;> norm_num

theorem hoop_stress_MPa : (0.3e6 : ℝ) * 0.03 / 0.0025 / 1e6 = 3.6 := by norm_num

theorem round_trip_us :
    (269 : ℝ) < 2 * 0.2 / 1482.66 * 1e6 ∧ (2 : ℝ) * 0.2 / 1482.66 * 1e6 < 270 := by
  constructor <;> norm_num

end WikiPhysics.GlassBottle
