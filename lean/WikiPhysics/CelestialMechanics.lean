import WikiPhysics.Basic

/-!
# מכניקה שמימית — classic numbers

* Kepler's third law for the Earth: `T² = 4π² a³/GM☉` gives 365.25 days.
* Mercury: general-relativistic perihelion advance `6πGM/(c²a(1−e²))` per orbit, about 43″ per
  century (the π of the formula cancels against the radian → arcsecond conversion).
* Vis-viva at `r = a`: `v² = GM/a`.
* Routh's criterion for L4/L5: `27μ(1−μ) < 1`, i.e. `μ < 0.0385`; true for Earth–Moon and Sun–Jupiter.
* Hill radius of the Earth: `a (m/3M)^{1/3} ≈ 0.01 a ≈ 1.5 million km`.
-/

namespace WikiPhysics.CelestialMechanics
open WikiPhysics

def GM_sun : ℝ := 1.32712440018e20
def AU : ℝ := 1.495978707e11

/-- Kepler III for the Earth: `4π² a³/GM` lies between (365.2 d)² and (365.3 d)². -/
theorem earth_year :
    (365.2 * 86400) ^ 2 < 4 * Real.pi ^ 2 * AU ^ 3 / GM_sun ∧
    4 * Real.pi ^ 2 * AU ^ 3 / GM_sun < (365.3 * 86400) ^ 2 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have q1 : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have q2 : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
  unfold AU GM_sun
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

/-- Mercury: `a = 5.7909 × 10¹⁰ m`, `e = 0.2056`, period 87.969 d. Advance per century in arcseconds:
`6 · GM/(c² a (1−e²)) · (36525/87.969) · 648000` (the factor π of `6π` and of `180°/π` cancel). -/
theorem mercury_gr :
    42.9 < 6 * (GM_sun / (c ^ 2 * 5.7909e10 * (1 - 0.2056 ^ 2))) * (36525 / 87.969) * 648000 ∧
    6 * (GM_sun / (c ^ 2 * 5.7909e10 * (1 - 0.2056 ^ 2))) * (36525 / 87.969) * 648000 < 43.1 := by
  unfold GM_sun c; constructor <;> norm_num

/-- Vis-viva `v² = GM(2/r − 1/a)` at `r = a` gives the circular speed `GM/a`. -/
theorem vis_viva_circular (GM a : ℝ) (ha : a ≠ 0) : GM * (2 / a - 1 / a) = GM / a := by
  field_simp <;> ring

/-- Earth's orbital speed `√(GM/a)` is between 29.7 and 29.8 km/s. -/
theorem earth_speed : (29700 : ℝ) ^ 2 < GM_sun / AU ∧ GM_sun / AU < (29800 : ℝ) ^ 2 := by
  unfold GM_sun AU; constructor <;> norm_num

/-- Routh's criterion: L4/L5 are linearly stable when `27 μ (1 − μ) < 1`. -/
theorem routh_earth_moon : 27 * (0.01215 : ℝ) * (1 - 0.01215) < 1 := by norm_num
theorem routh_sun_jupiter : 27 * (0.000954 : ℝ) * (1 - 0.000954) < 1 := by norm_num
/-- …and the threshold `μ ≈ 0.0385`: just below it the criterion holds, just above it fails. -/
theorem routh_threshold : 27 * (0.0385 : ℝ) * (1 - 0.0385) < 1 ∧ 1 < 27 * (0.0386 : ℝ) * (1 - 0.0386) := by
  constructor <;> norm_num

/-- Hill radius of the Earth: `m/(3M) = 3.003 × 10⁻⁶ / 3` lies between `0.0099³` and `0.0101³`,
so `r_H ≈ 0.01 AU ≈ 1.5 × 10⁹ m`. -/
theorem hill_earth : (0.0099 : ℝ) ^ 3 < 3.003e-6 / 3 ∧ (3.003e-6 : ℝ) / 3 < 0.0101 ^ 3 := by
  constructor <;> norm_num

end WikiPhysics.CelestialMechanics
