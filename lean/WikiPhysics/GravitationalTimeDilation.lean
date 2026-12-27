import WikiPhysics.Basic

/-!
# Gravitational time dilation (התארכות זמן כבידתית)

Checks of the derivations and worked numbers in the article.

Exact statements:
* `weak_field_bound`: `√(1-x) ≤ 1 - x/2`, so the exact Schwarzschild factor is never above the weak-field one;
* `orbit_net`: height and speed effects add up to `(GM/c²)(1/R - 3/(2r))`, and `orbit_cancel`: this vanishes
  exactly at `r = 3R/2`;
* `throw_optimum`: for the family `z = a t (T - t)` the extra proper time `T³(g a - a²)/6` is largest at `a = g/2`;
* `centre_uniform`: potential difference centre–surface `gR/2` for a uniform sphere (`∫₀ᴿ g r/R dr`).

Numbers: 1 m, Earth and Sun per year, neutron star and `1.5 r_s` factors, GPS (45.7, 7.2, 38.4 μs per day and 11.5 km),
centre of the Earth, a two-second throw.

Experiment (one axiom):
* `shift_33cm` with `shift_33cm_bar`: `(4.1 ± 1.6)·10⁻¹⁷` for clocks 33 cm apart in height
  (published bar, Chou et al. 2010, quoted from memory).
* `relativity_within_error_bar`: `gh/c² = 3.6·10⁻¹⁷` lies inside;
* `newton_outside_error_bar`: no effect at all (absolute time) is excluded.

Not checked here: the derivation of the Schwarzschild metric, the 2.5 years of the real Earth model, and
the other experiments listed.
-/

namespace WikiPhysics.GravitationalTimeDilation

noncomputable section

theorem weak_field_bound (x : ℝ) (hx : x ≤ 1) : Real.sqrt (1 - x) ≤ 1 - x / 2 := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · linarith
  · nlinarith [sq_nonneg x]

theorem orbit_net (k R0 r : ℝ) (hR : R0 ≠ 0) (hr : r ≠ 0) :
    k * (1 / R0 - 1 / r) - k / (2 * r) = k * (1 / R0 - 3 / (2 * r)) := by
  field_simp
  ring

theorem orbit_cancel (R0 r : ℝ) (hR : 0 < R0) (hr : 0 < r) :
    1 / R0 - 3 / (2 * r) = 0 ↔ r = 3 / 2 * R0 := by
  have h1 := hR.ne'
  have h2 := hr.ne'
  have e : 1 / R0 - 3 / (2 * r) = (2 * r - 3 * R0) / (2 * r * R0) := by field_simp
  rw [e, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · linarith
    · exact absurd h (by positivity)
  · intro h
    left
    linarith

theorem throw_optimum (g a T : ℝ) (hT : 0 ≤ T) :
    T ^ 3 / 6 * (g * a - a ^ 2) ≤ T ^ 3 / 6 * (g * (g / 2) - (g / 2) ^ 2) := by
  have h : 0 ≤ T ^ 3 / 6 := by positivity
  apply mul_le_mul_of_nonneg_left _ h
  nlinarith [sq_nonneg (a - g / 2)]

theorem centre_uniform (g R0 : ℝ) (hR : R0 ≠ 0) : ∫ r in (0:ℝ)..R0, g * r / R0 = g * R0 / 2 := by
  have e : (fun r : ℝ => g * r / R0) = fun r => (g / R0) * r := by
    funext r; ring
  rw [e, intervalIntegral.integral_const_mul, integral_id]
  field_simp
  ring

/-! ## Numbers -/

def c0 : ℝ := 299792458
def GMe : ℝ := 3.986004e14

theorem per_metre : 1.09e-16 < 9.80665 / c0 ^ 2 ∧ 9.80665 / c0 ^ 2 < 1.1e-16 := by
  unfold c0; constructor <;> norm_num

theorem earth_year : 0.0219 < GMe / 6.371e6 / c0 ^ 2 * 3.15576e7 ∧ GMe / 6.371e6 / c0 ^ 2 * 3.15576e7 < 0.0220 := by
  unfold c0 GMe; constructor <;> norm_num

theorem sun_year : 66.9 < 1.32712e20 / 6.957e8 / c0 ^ 2 * 3.15576e7 ∧
    1.32712e20 / 6.957e8 / c0 ^ 2 * 3.15576e7 < 67.0 := by
  unfold c0; constructor <;> norm_num

theorem neutron_star : 0.80 < Real.sqrt (1 - 0.345) ∧ Real.sqrt (1 - 0.345) < 0.81 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem photon_sphere : 0.577 < Real.sqrt (1 - 1 / 1.5) ∧ Real.sqrt (1 - 1 / 1.5) < 0.578 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- GPS, microseconds per day. -/
def gpsHeight : ℝ := GMe / c0 ^ 2 * (1 / 6.378137e6 - 1 / 2.6561e7) * 86400e6
def gpsSpeed : ℝ := GMe / c0 ^ 2 / (2 * 2.6561e7) * 86400e6

theorem gps : 45.6 < gpsHeight ∧ gpsHeight < 45.7 ∧ 7.21 < gpsSpeed ∧ gpsSpeed < 7.22 ∧
    38.4 < gpsHeight - gpsSpeed ∧ gpsHeight - gpsSpeed < 38.5 := by
  unfold gpsHeight gpsSpeed GMe c0
  norm_num

theorem gps_range : 11.5 < 38.44e-6 * c0 / 1000 ∧ 38.44e-6 * c0 / 1000 < 11.6 := by
  unfold c0; constructor <;> norm_num

theorem young_centre : 1.55 < 9.8 * 6.371e6 / (2 * c0 ^ 2) * 4.5e9 ∧ 9.8 * 6.371e6 / (2 * c0 ^ 2) * 4.5e9 < 1.57 := by
  unfold c0; constructor <;> norm_num

theorem two_second_throw : 3.55e-16 < 2 ^ 3 * 9.8 ^ 2 / (24 * c0 ^ 2) ∧ 2 ^ 3 * 9.8 ^ 2 / (24 * c0 ^ 2) < 3.57e-16 := by
  unfold c0; constructor <;> norm_num

/-! ## Optical clocks 33 cm apart -/

axiom shift_33cm : ℝ
axiom shift_33cm_bar : (pm 4.1e-17 1.6e-17).mem shift_33cm

def grShift : ℝ := 9.80 * 0.33 / c0 ^ 2

theorem gr_value : 3.59e-17 < grShift ∧ grShift < 3.61e-17 := by
  unfold grShift c0; constructor <;> norm_num

theorem relativity_within_error_bar : (pm 4.1e-17 1.6e-17).mem grShift := by
  unfold grShift c0
  constructor
  · show (4.1e-17 - 1.6e-17 : ℝ) ≤ _; norm_num
  · show _ ≤ (4.1e-17 + 1.6e-17 : ℝ); norm_num

theorem newton_outside_error_bar : 0 < shift_33cm := by
  have h : (4.1e-17 - 1.6e-17 : ℝ) ≤ shift_33cm := shift_33cm_bar.1
  have h2 : (0 : ℝ) < 4.1e-17 - 1.6e-17 := by norm_num
  linarith

end

end WikiPhysics.GravitationalTimeDilation
