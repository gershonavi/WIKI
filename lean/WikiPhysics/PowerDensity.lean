import WikiPhysics.Basic

/-!
# Power density (צפיפות הספק)

Exact statements:
* `flux`: a sphere that produces `q` per volume sends `qR/3` through its surface;
* `max_power`: `V I - r I² ≤ V²/(4r)`, with equality at `I = V/(2r)`;
* `rod`: `T = T₀ - q r²/(4k)` satisfies the heat balance `-k T' = q r / 2`;
* `sun_less_than_human`: the mean power density of the Sun is below that of a resting person by more than 4000.

Experiment (axiom with a bar of ours):
* `T_sun`: effective temperature of the Sun, 5772 K, bar ±5 K (IAU nominal value 5772 K; the bar is **ours**).
* `sun_within_error_bar`: `σ T⁴ = q R / 3` with the nominal luminosity and radius gives a temperature inside the bar.

The figures for the reactor, the plasma, the battery cell and the engine are typical textbook values, from memory;
only the arithmetic is checked. Fusion reactivity at 10 keV: 1.1e-22 m³/s.
-/

namespace WikiPhysics.PowerDensity

noncomputable section

open Real

theorem flux (q R : ℝ) (hR : R ≠ 0) : (4 / 3 * π * R ^ 3 * q) / (4 * π * R ^ 2) = q * R / 3 := by
  have := Real.pi_ne_zero
  field_simp

theorem max_power (V r I : ℝ) (hr : 0 < r) : V * I - r * I ^ 2 ≤ V ^ 2 / (4 * r) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (V - 2 * r * I)]

theorem max_power_at (V r : ℝ) (hr : r ≠ 0) :
    V * (V / (2 * r)) - r * (V / (2 * r)) ^ 2 = V ^ 2 / (4 * r) := by
  field_simp
  ring

theorem rod (T0 q k r : ℝ) (hk : k ≠ 0) :
    HasDerivAt (fun r => T0 - q / (4 * k) * r ^ 2) (-(q * r / 2) / k) r := by
  have h := ((hasDerivAt_pow 2 r).const_mul (q / (4 * k))).const_sub T0
  convert h using 1
  field_simp
  ring

/-! ## The Sun -/

def L_sun : ℝ := 3.828e26
def R_sun : ℝ := 6.957e8
/-- mean power density, W/m³ -/
def q_sun : ℝ := L_sun / (4 / 3 * π * R_sun ^ 3)

theorem q_sun_value : (0.271 : ℝ) < q_sun ∧ q_sun < (0.272 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  unfold q_sun L_sun R_sun
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-- 80 W in 0.07 m³ -/
theorem sun_less_than_human : 4000 * q_sun < 80 / 0.07 := by
  have h := q_sun_value.2
  have h2 : (4000 * 0.272 : ℝ) < 80 / 0.07 := by norm_num
  linarith

/-- effective temperature, K -/
axiom T_sun : ℝ
axiom T_sun_bar : (pm 5772 5).mem T_sun

/-- `σ T⁴` at the two ends of the bar encloses the flux `L / (4 π R²)` -/
theorem sun_within_error_bar :
    5.670374e-8 * (5772 - 5 : ℝ) ^ 4 < L_sun / (4 * π * R_sun ^ 2) ∧
    L_sun / (4 * π * R_sun ^ 2) < 5.670375e-8 * (5772 + 5 : ℝ) ^ 4 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  unfold L_sun R_sun
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-! ## Worked numbers -/

theorem fuel_rod : (419 : ℝ) < 3e8 * (4.1e-3) ^ 2 / (4 * 3) ∧ (3e8 * (4.1e-3) ^ 2 / (4 * 3) : ℝ) < (421 : ℝ) := by norm_num

theorem fusion : (7.7e5 : ℝ) < (1e20) ^ 2 / 4 * 1.1e-22 * (17.6 * 1.602176634e-13) ∧
    ((1e20) ^ 2 / 4 * 1.1e-22 * (17.6 * 1.602176634e-13) : ℝ) < (7.8e5 : ℝ) := by norm_num

theorem battery : (3.6 ^ 2 / (4 * 0.030) : ℝ) = 108 ∧ (3.6 * 10 - 0.030 * 10 ^ 2 : ℝ) = 33 ∧
    (33 / 16.5e-6 : ℝ) = 2e6 := by norm_num

theorem engine : (1e6 * 100 / 2 : ℝ) = 5e7 := by norm_num

theorem wind : (1.225 * 10 ^ 3 / 2 : ℝ) = 612.5 := by norm_num

end

end WikiPhysics.PowerDensity
