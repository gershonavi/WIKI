import WikiPhysics.Basic

/-!
# Global Positioning System — מערכת מיקום גלובלית

Checks of the worked numbers in the article.

* Orbit: with `GM = 3.986004418·10¹⁴ m³/s²` and the half-sidereal-day period
  `T = 43082 s`, Kepler's third law `a³ = GM T²/(4π²)` is satisfied by `a ≈ 26 560 km`
  (`kepler_radius`: `a = 2.656·10⁷ m` gives `a³ 4π² / (GM T²)` between 0.999 and 1.001).
* Clock rates (exact SI `c`; `R = 6.371·10⁶ m`, `a = 2.656175·10⁷ m`):
  `sr_rate`: the special-relativistic slowing `v²/(2c²) = GM/(2ac²)` is 7.20–7.22 µs/day;
  `gr_rate`: the gravitational speeding-up `GM(1/R − 1/a)/c²` is 45.70–45.73 µs/day;
  `net_rate`: their difference is 38.49–38.52 µs/day.
* **Experimental axiom** `observed_net_rate`: the net offset of the orbiting clocks, ≈ 38 µs/day
  (the value quoted by the English article). The bar [37.5, 39.5] µs/day is **ours**, chosen to
  cover the rounding of "about 38" and the neglected ground-rotation and orbital-eccentricity terms;
  it is not a published uncertainty. `net_rate_within_error_bar`: the theory lies inside it;
  `net_rate_close_to_observed`: theory and axiom differ by at most 1.02 µs/day.
* `factory_offset`: `10.23 MHz × (1 − 4.4647·10⁻¹⁰) = 10.229 999 995 43 MHz` to 10⁻⁵ Hz.
* `range_error_per_day`: 38 µs × c is between 11.3 and 11.5 km.
* `chip_length`: one C/A chip, `c / 1.023 MHz`, is 293.0–293.1 m.
* `iono_L1`, `iono_L2`: the ionospheric delay `40.3·TEC/f²` for TEC = 5·10¹⁷ m⁻² is
  8.1–8.2 m at L1 and 13.3–13.4 m at L2; `iono_free`: the combination
  `(f₁²ρ₁ − f₂²ρ₂)/(f₁² − f₂²)` removes any delay of the form `K/f²` exactly.
* `toy_fix`: the article's planar example (four beacons, clock bias) is solved by
  `x = 1, y = 2, b = 2`, and the three difference equations have that unique solution.
-/

namespace WikiPhysics.GlobalPositioningSystem

noncomputable section

def c : ℝ := 299792458
def GM : ℝ := 398600441800000
def R : ℝ := 6371000
def a : ℝ := 26561750
def day : ℝ := 86400

/-- fractional rate of the SR (velocity) effect, using v² = GM/a for a circular orbit -/
def srFrac : ℝ := GM / (2 * a * c ^ 2)
/-- fractional rate of the GR (potential) effect -/
def grFrac : ℝ := GM / c ^ 2 * (1 / R - 1 / a)
def netFrac : ℝ := grFrac - srFrac

/-- microseconds per day -/
def perDay (x : ℝ) : ℝ := x * day * 1000000

theorem kepler_radius :
    (0.999 : ℝ) < (26560000 : ℝ) ^ 3 * (4 * Real.pi ^ 2) / (GM * 43082 ^ 2) ∧
    (26560000 : ℝ) ^ 3 * (4 * Real.pi ^ 2) / (GM * 43082 ^ 2) < 1.001 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp1 : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have hp2 : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
  unfold GM
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

theorem sr_rate : (7.20 : ℝ) < perDay srFrac ∧ perDay srFrac < 7.22 := by
  unfold perDay srFrac GM a c day; constructor <;> norm_num

theorem gr_rate : (45.70 : ℝ) < perDay grFrac ∧ perDay grFrac < 45.73 := by
  unfold perDay grFrac GM a c day R; constructor <;> norm_num

theorem net_rate : (38.49 : ℝ) < perDay netFrac ∧ perDay netFrac < 38.52 := by
  unfold perDay netFrac grFrac srFrac GM a c day R; constructor <;> norm_num

/-- Observed net rate of GPS satellite clocks relative to ground clocks, µs/day
(≈ 38; the bar is ours). -/
axiom observed_net_rate : ℝ
axiom observed_net_rate_bar : (37.5 : ℝ) ≤ observed_net_rate ∧ observed_net_rate ≤ 39.5

theorem net_rate_within_error_bar :
    (37.5 : ℝ) ≤ perDay netFrac ∧ perDay netFrac ≤ 39.5 := by
  have h := net_rate
  constructor <;> linarith [h.1, h.2]

theorem net_rate_close_to_observed :
    |perDay netFrac - observed_net_rate| ≤ 1.02 := by
  have h := net_rate
  have hb := observed_net_rate_bar
  rw [abs_le]; constructor <;> linarith [h.1, h.2, hb.1, hb.2]

theorem factory_offset :
    |(10230000 : ℝ) * (1 - 4.4647e-10) - 10229999.99543| < 0.00001 := by
  rw [abs_lt]; constructor <;> norm_num

theorem range_error_per_day : (11300 : ℝ) < 38e-6 * c ∧ 38e-6 * c < 11500 := by
  unfold c; constructor <;> norm_num

theorem chip_length : (293.0 : ℝ) < c / 1023000 ∧ c / 1023000 < 293.1 := by
  unfold c; constructor <;> norm_num

def f1 : ℝ := 1575420000
def f2 : ℝ := 1227600000

theorem iono_L1 : (8.1 : ℝ) < 40.3 * 5e17 / f1 ^ 2 ∧ 40.3 * 5e17 / f1 ^ 2 < 8.2 := by
  unfold f1; constructor <;> norm_num

theorem iono_L2 : (13.3 : ℝ) < 40.3 * 5e17 / f2 ^ 2 ∧ 40.3 * 5e17 / f2 ^ 2 < 13.4 := by
  unfold f2; constructor <;> norm_num

/-- The ionosphere-free combination removes any delay `K/f²`. -/
theorem iono_free (r K g1 g2 : ℝ) (h1 : g1 ≠ 0) (h2 : g2 ≠ 0) (h : g1 ^ 2 - g2 ^ 2 ≠ 0) :
    (g1 ^ 2 * (r + K / g1 ^ 2) - g2 ^ 2 * (r + K / g2 ^ 2)) / (g1 ^ 2 - g2 ^ 2) = r := by
  have e1 : g1 ^ 2 * (r + K / g1 ^ 2) = g1 ^ 2 * r + K := by
    first | (field_simp; ring) | field_simp
  have e2 : g2 ^ 2 * (r + K / g2 ^ 2) = g2 ^ 2 * r + K := by
    first | (field_simp; ring) | field_simp
  rw [e1, e2, div_eq_iff h]; ring

/-- planar toy fix: beacons (1,12), (13,7), (-7,8), (9,17); pseudoranges 12, 15, 12, 19 -/
def resid (x y b px py ρ : ℝ) : ℝ := (x - px) ^ 2 + (y - py) ^ 2 - (ρ - b) ^ 2

theorem toy_fix :
    resid 1 2 2 1 12 12 = 0 ∧ resid 1 2 2 13 7 15 = 0 ∧
    resid 1 2 2 (-7) 8 12 = 0 ∧ resid 1 2 2 9 17 19 = 0 := by
  unfold resid; norm_num

theorem toy_unique (x y b : ℝ)
    (e2 : -24 * x + 10 * y + 6 * b = 8) (e3 : 2 * x + y = 4) (e4 : -16 * x - 10 * y + 14 * b = -8) :
    x = 1 ∧ y = 2 ∧ b = 2 := by
  refine ⟨by linarith, by linarith, by linarith⟩

end

end WikiPhysics.GlobalPositioningSystem
