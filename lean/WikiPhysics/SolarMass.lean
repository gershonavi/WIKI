import WikiPhysics.Basic

/-!
# Solar mass (מסת השמש)

**Experimental axiom**: `M = (1.98841 ± 0.00005) × 10³⁰ kg`, from the ephemeris value of `GM` and CODATA
`G = 6.67430(15) × 10⁻¹¹`. The propagated one-sigma error is 0.000045; the bar 0.00005 is that value rounded up (ours).

* Kepler's third law with the Earth's orbit (semi-major axis 1.49598 × 10¹¹ m, sidereal year) gives a
  mass inside the bar.
* The planet's mass cancels; Newton's ratio of Sun to Earth and its cubic sensitivity to the solar parallax.
* Geometric units, radiative mass loss, recession of the Earth, main-sequence lifetime.
The mass-loss total 9 × 10⁻¹⁴ per year includes a solar-wind estimate from the literature.
* Second axiom: total mass of Sirius A+B, `3.081 ± 0.034` solar masses (Bond et al. 2017, looked up); `sirius_within_error_bar` from the published
*   axis, parallax and period (the published mass uses the same data, so this checks the arithmetic of Kepler's law, not an independent theory).
* `density_formula`, `density_number`, `surface_gravity`, `escape_speed`, `barycentre`, `galactic_centre`, `sirius_split`.
* `light_bending`: `4GM/(c²R)` in arcseconds.
-/

namespace WikiPhysics.SolarMass

open Real

noncomputable section

axiom Msun : ℝ
axiom Msun_bar : (pm 1.98841e30 0.00005e30).mem Msun

def G : ℝ := 6.67430e-11
def GMsun : ℝ := 1.32712440e20

theorem ephemeris_within_error_bar : (pm 1.98841e30 0.00005e30).mem (GMsun / G) := by
  unfold GMsun G
  constructor
  · show (1.98841e30 : ℝ) - 0.00005e30 ≤ _
    norm_num
  · show _ ≤ (1.98841e30 : ℝ) + 0.00005e30
    norm_num

/-- the planet's mass cancels -/
theorem kepler (m a T GM : ℝ) (hm : m ≠ 0) (ha : a ≠ 0) (hT : T ≠ 0)
    (h : m * (2 * π / T) ^ 2 * a = GM * m / a ^ 2) : GM = 4 * π ^ 2 * a ^ 3 / T ^ 2 := by
  field_simp at h ⊢
  linarith

def keplerMass : ℝ := 4 * π ^ 2 * (1.49598e11) ^ 3 / (365.256363 * 86400) ^ 2 / G
theorem pi_sq_bounds : 9.86960 < π ^ 2 ∧ π ^ 2 < 9.86961 := by
  have h1 := Real.pi_gt_d6; have h2 := Real.pi_lt_d6
  norm_num at h1 h2
  constructor <;> nlinarith
theorem kepler_within_error_bar : (pm 1.98841e30 0.00005e30).mem keplerMass := by
  have h := pi_sq_bounds
  have e : keplerMass = π ^ 2 * (4 * (1.49598e11) ^ 3 / (365.256363 * 86400) ^ 2 / G) := by
    unfold keplerMass; ring
  have hp : (0 : ℝ) < 4 * (1.49598e11) ^ 3 / (365.256363 * 86400) ^ 2 / G := by unfold G; positivity
  constructor
  · show (1.98841e30 : ℝ) - 0.00005e30 ≤ keplerMass
    rw [e]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h.1.le hp.le)
    unfold G; norm_num
  · show keplerMass ≤ (1.98841e30 : ℝ) + 0.00005e30
    rw [e]
    refine le_trans (mul_le_mul_of_nonneg_right h.2.le hp.le) ?_
    unfold G; norm_num

theorem relative_error : |(0.00015 : ℝ) / 6.67430 - 2.2e-5| < 0.1e-5 := by rw [abs_lt]; constructor <;> norm_num
theorem error_in_earths : 7 < (0.000045e30 : ℝ) / 5.972e24 ∧ (0.000045e30 : ℝ) / 5.972e24 < 8 := by
  constructor <;> norm_num
theorem jupiter_check : |(5.203 : ℝ) ^ 3 / 11.862 ^ 2 - 1.001| < 0.0002 := by rw [abs_lt]; constructor <;> norm_num

/-! ## Newton -/

theorem newton_ratio : |((149598000 : ℝ) / 384400) ^ 3 * (27.3217 / 365.256) ^ 2 - 329800| < 100 := by
  rw [abs_lt]; constructor <;> norm_num
def recomputed (P : ℝ) : ℝ := 332946 * (8.794 / P) ^ 3
theorem edition_1 : |recomputed 20 / 28700 - 1| < 0.02 := by unfold recomputed; rw [abs_lt]; constructor <;> norm_num
theorem edition_2 : |recomputed 10 / 227512 - 1| < 0.01 := by unfold recomputed; rw [abs_lt]; constructor <;> norm_num
/-- the third edition is not reproduced: 15 % off -/
theorem edition_3 : 1.15 < recomputed 10.5 / 169282 ∧ recomputed 10.5 / 169282 < 1.16 := by
  unfold recomputed; constructor <;> norm_num

/-! ## Units, mass loss -/

theorem as_length : |GMsun / c ^ 2 - 1476.6| < 0.1 := by unfold GMsun c; rw [abs_lt]; constructor <;> norm_num
theorem as_time : |GMsun / c ^ 3 * 1e6 - 4.9255| < 0.0001 := by unfold GMsun c; rw [abs_lt]; constructor <;> norm_num
theorem radiation_loss : |(3.828e26 : ℝ) / c ^ 2 - 4.26e9| < 0.01e9 := by unfold c; rw [abs_lt]; constructor <;> norm_num
theorem radiation_loss_year : |(4.26e9 : ℝ) * 31557600 / 1.98841e30 - 6.76e-14| < 0.01e-14 := by
  rw [abs_lt]; constructor <;> norm_num
/-- `M a` constant: `M' a + M a' = 0` -/
theorem recession (M a M' a' : ℝ) (hM : M ≠ 0) (ha : a ≠ 0) (h : M' * a + M * a' = 0) : a' / a = -(M' / M) := by
  field_simp; linarith
theorem recession_number : |(9e-14 : ℝ) * 1.496e11 * 100 - 1.35| < 0.01 := by rw [abs_lt]; constructor <;> norm_num
theorem lifetime : |(0.1 : ℝ) * 0.007 * 1.98841e30 * c ^ 2 / 3.828e26 / 31557600 - 1.036e10| < 0.001e10 := by
  unfold c; rw [abs_lt]; constructor <;> norm_num

theorem density_formula (G M R a T : ℝ) (hG : G ≠ 0) (hR : R ≠ 0) (hT : T ≠ 0) (h : G * M = 4 * π ^ 2 * a ^ 3 / T ^ 2) :
    M / (4 / 3 * π * R ^ 3) = 3 * π / (G * T ^ 2) * (a / R) ^ 3 := by
  have hp : π ≠ 0 := Real.pi_ne_zero
  have hM : M = 4 * π ^ 2 * a ^ 3 / T ^ 2 / G := by rw [← h]; field_simp
  rw [hM]; field_simp <;> ring
theorem density_number : |(3 * 3.14159 / (6.6743e-11 * (3.155815e7) ^ 2) * 215.03 ^ 3 : ℝ) - 1410| < 2 := by
  rw [abs_lt]; constructor <;> norm_num
theorem surface_gravity : |GMsun / (6.957e8) ^ 2 - 274.2| < 0.1 := by unfold GMsun; rw [abs_lt]; constructor <;> norm_num
theorem escape_speed : (617e3 : ℝ) ^ 2 < 2 * GMsun / 6.957e8 ∧ 2 * GMsun / 6.957e8 < (618e3 : ℝ) ^ 2 := by
  unfold GMsun; constructor <;> norm_num
/-- the centre of mass of Sun and Jupiter lies outside the photosphere -/
theorem barycentre : (6.957e8 : ℝ) < 5.2044 * 1.495979e11 / 1048.35 := by norm_num

axiom sirius : ℝ
axiom sirius_bar : (pm 3.081 0.034).mem sirius
theorem sirius_within_error_bar : (pm 3.081 0.034).mem ((7.4957 / 0.3789) ^ 3 / 50.1284 ^ 2) := by
  constructor
  · show (3.081 : ℝ) - 0.034 ≤ _
    norm_num
  · show _ ≤ (3.081 : ℝ) + 0.034
    norm_num
theorem sirius_split : |(2.4761 / 7.4957 * 3.081 : ℝ) - 1.018| < 0.001 := by rw [abs_lt]; constructor <;> norm_num
theorem galactic_centre : |((0.12507 * 8179) ^ 3 / 16.05 ^ 2 : ℝ) - 4.155e6| < 0.005e6 := by
  rw [abs_lt]; constructor <;> norm_num

theorem light_bending : |(4 * 1476.6 / 6.957e8 * 206264.8 : ℝ) - 1.751| < 0.001 := by rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.SolarMass
