import WikiPhysics.Basic

/-!
# Gravitational redshift (הסחה לאדום כבידתית)

Checks of the derivations and worked numbers in the article.

Theory and arithmetic (no data):
* `elevator_doppler`: in a rocket accelerating at g, light needs t = h/c to climb h, the receiver
  has then gained Δv = g t, and the first-order Doppler shift Δv/c equals g h/c².
* `exact_ge_weak`: for 0 ≤ x < 1/2, 1 + x ≤ 1/√(1 − 2x), i.e. the exact Schwarzschild redshift is at
  least the weak-field value x = GM/(Rc²) (from (1 + x)²(1 − 2x) = 1 − 3x² − 2x³ ≤ 1).
* `pound_rebka_z`: g h/c² for g = 9.81 m/s², h = 22.5 m lies in (2.455, 2.457) × 10⁻¹⁵.
* `neutron_star_z`: a 1.4 M_⊙, 12 km neutron star has 1/√(1 − r_s/R) − 1 ∈ (0.2350, 0.2354).
* `gps_grav`, `gps_vel`, `gps_net`: for a GPS orbit (r = 26 560 km, R_E = 6371 km,
  GM_E = 3.986004418 × 10¹⁴) the gravitational gain is 45.7–45.8 µs/day, the speed loss
  GM/(2rc²) is 7.20–7.25 µs/day, and the net 38.4–38.6 µs/day (Earth's rotation ignored).

Experiment (three axioms, values as published; quoted from the English article or from memory):
* `solar_shift` ∈ 638 ± 6 m/s: solar Fe-line redshift in Moon-reflected sunlight (2020, as cited
  in the English article). `solar_within_error_bar`: GM_⊙/(R_⊙c) − GM_⊙/(AU c) with
  GM_⊙ = 1.32712440018 × 10²⁰, R_⊙ = 6.957 × 10⁸ m (IAU nominal), AU exact, lies in
  (633.3, 633.4) m/s, inside the bar. `no_shift_excluded`: zero shift is outside.
* `pound_rebka_ratio` ∈ 1.05 ± 0.10 (measured/predicted, 1960, from memory) and
  `pound_snider_ratio` ∈ 0.9990 ± 0.0076 (1965, from memory): general relativity's ratio 1 is
  inside both (`gr_within_pound_rebka`, `gr_within_pound_snider`).
-/

namespace WikiPhysics.GravitationalRedshift

noncomputable section

theorem elevator_doppler (g h cc : ℝ) (hc : cc ≠ 0) : (g * (h / cc)) / cc = g * h / cc ^ 2 := by
  first | (field_simp; ring) | field_simp | ring

theorem exact_ge_weak (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1 / 2) :
    1 + x ≤ 1 / Real.sqrt (1 - 2 * x) := by
  have hpos : 0 < 1 - 2 * x := by linarith
  have hs : 0 < Real.sqrt (1 - 2 * x) := Real.sqrt_pos.mpr hpos
  rw [le_div_iff₀ hs]
  have key : ((1 + x) * Real.sqrt (1 - 2 * x)) ^ 2 ≤ 1 := by
    rw [mul_pow, Real.sq_sqrt hpos.le]
    nlinarith [sq_nonneg x, mul_nonneg h0 (sq_nonneg x)]
  have hnn : 0 ≤ (1 + x) * Real.sqrt (1 - 2 * x) := by positivity
  nlinarith [key, hnn]

theorem pound_rebka_z :
    (2.455e-15 : ℝ) < 9.81 * 22.5 / c ^ 2 ∧ 9.81 * 22.5 / c ^ 2 < 2.457e-15 := by
  unfold c; constructor <;> norm_num

/-- 1 − r_s/R for the neutron-star example. -/
def uNS : ℝ := 1 - 2 * (1.4 * 1.32712440018e20) / c ^ 2 / 12e3

theorem uNS_bounds : (0.65545 : ℝ) < uNS ∧ uNS < 0.65546 := by
  unfold uNS c; constructor <;> norm_num

theorem neutron_star_z :
    (0.2350 : ℝ) < 1 / Real.sqrt uNS - 1 ∧ 1 / Real.sqrt uNS - 1 < 0.2354 := by
  obtain ⟨u1, u2⟩ := uNS_bounds
  have s1 : (0.8095 : ℝ) ≤ Real.sqrt uNS := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; nlinarith
  have s2 : Real.sqrt uNS ≤ (0.8097 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  have hs : 0 < Real.sqrt uNS := by linarith
  constructor
  · have : (1.2350 : ℝ) < 1 / Real.sqrt uNS := by
      rw [lt_div_iff₀ hs]; nlinarith
    linarith
  · have : 1 / Real.sqrt uNS < (1.2354 : ℝ) := by
      rw [div_lt_iff₀ hs]; nlinarith
    linarith

def GMe : ℝ := 3.986004418e14

theorem gps_grav :
    (45.7 : ℝ) < GMe / c ^ 2 * (1 / 6.371e6 - 1 / 26.56e6) * 86400e6 ∧
    GMe / c ^ 2 * (1 / 6.371e6 - 1 / 26.56e6) * 86400e6 < 45.8 := by
  unfold GMe c; constructor <;> norm_num

theorem gps_vel :
    (7.20 : ℝ) < GMe / (2 * 26.56e6 * c ^ 2) * 86400e6 ∧
    GMe / (2 * 26.56e6 * c ^ 2) * 86400e6 < 7.25 := by
  unfold GMe c; constructor <;> norm_num

theorem gps_net :
    (38.4 : ℝ) < GMe / c ^ 2 * (1 / 6.371e6 - 1 / 26.56e6) * 86400e6 - GMe / (2 * 26.56e6 * c ^ 2) * 86400e6 ∧
    GMe / c ^ 2 * (1 / 6.371e6 - 1 / 26.56e6) * 86400e6 - GMe / (2 * 26.56e6 * c ^ 2) * 86400e6 < 38.6 := by
  unfold GMe c; constructor <;> norm_num

/-! ### The Sun -/

def GMsun : ℝ := 1.32712440018e20
def Rsun : ℝ := 6.957e8
def AU : ℝ := 1.495978707e11

/-- Predicted solar redshift seen at 1 AU, as a velocity (m/s). -/
def solarPred : ℝ := GMsun / (Rsun * c) - GMsun / (AU * c)

def barSun : Bar := pm 638 6

axiom solar_shift : ℝ
axiom solar_shift_measured : barSun.mem solar_shift

theorem solarPred_value : (633.3 : ℝ) < solarPred ∧ solarPred < 633.4 := by
  unfold solarPred GMsun Rsun AU c; constructor <;> norm_num

theorem solar_within_error_bar : barSun.mem solarPred := by
  obtain ⟨a, b⟩ := solarPred_value
  unfold barSun pm Bar.mem; constructor <;> linarith

theorem no_shift_excluded : ¬ barSun.mem 0 := by
  unfold barSun pm Bar.mem; norm_num

/-! ### Pound–Rebka and Pound–Snider -/

axiom pound_rebka_ratio : ℝ
axiom pound_rebka_measured : (pm 1.05 0.10).mem pound_rebka_ratio
axiom pound_snider_ratio : ℝ
axiom pound_snider_measured : (pm 0.9990 0.0076).mem pound_snider_ratio

theorem gr_within_pound_rebka : (pm 1.05 0.10).mem 1 := by
  unfold pm Bar.mem; norm_num

theorem gr_within_pound_snider : (pm 0.9990 0.0076).mem 1 := by
  unfold pm Bar.mem; norm_num

end

end WikiPhysics.GravitationalRedshift
