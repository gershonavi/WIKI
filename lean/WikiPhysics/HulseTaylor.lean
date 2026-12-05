import WikiPhysics.Basic

/-!
# Hulse–Taylor pulsar (PSR B1913+16)

Checks for the Hebrew article "פולסר הולס–טיילור":

* the Peters–Mathews enhancement `f(e) = (1 + 73e²/24 + 37e⁴/96)/(1 − e²)^{7/2}` at e = 0.617134 lies
  between 11.85 and 11.87;
* with semi-major axis a = 1.949×10⁹ m, periastron `a(1 − e)` and apastron `a(1 + e)` are 1.07 and
  4.53 solar radii (not 4.8);
* the orbital speeds from vis-viva, `v² = GM(2/r − 1/a)`, give 902 km/s and 214 km/s (relative);
* `da/dt = (2/3)(a/P_b) dP_b/dt` gives −3.5 m per year;
* the gravitational-wave power implied by the period decay, `G m₁m₂ Ṗ_b/(3 a P_b)`, is
  7.7–7.8 × 10²⁴ W, i.e. about 2.0 % of the solar luminosity (not 7.35×10²⁴ W);
* the cumulative periastron shift `½ (Ṗ_b/P_b) t²` after 30 years is about −38.6 s;
* the measured ratio of observed to predicted decay (Weisberg & Huang 2016, an axiom) is
  0.9983 ± 0.0016; general relativity (ratio 1) lies within two standard deviations.
-/

namespace WikiPhysics.HulseTaylor

open WikiPhysics

theorem enhancement (s r : ℝ) (hs : s = (1 - 0.617134 ^ 2) ^ 3) (hr : 0 < r)
    (hr2 : r ^ 2 = 1 - 0.617134 ^ 2) :
    11.85 < (1 + 73 / 24 * 0.617134 ^ 2 + 37 / 96 * 0.617134 ^ 4) / (s * r) ∧
    (1 + 73 / 24 * 0.617134 ^ 2 + 37 / 96 * 0.617134 ^ 4) / (s * r) < 11.87 := by
  have hr1 : 0.786 < r := by nlinarith
  have hr2' : r < 0.7870 := by nlinarith
  subst hs
  have hsr : 0 < (1 - 0.617134 ^ 2 : ℝ) ^ 3 * r := by positivity
  constructor
  · rw [lt_div_iff₀ hsr]; norm_num; nlinarith
  · rw [div_lt_iff₀ hsr]; norm_num; nlinarith

theorem periastron_apastron :
    (1.07 : ℝ) < 1.949032e9 * (1 - 0.617134) / 6.957e8 ∧ 1.949032e9 * (1 - 0.617134) / 6.957e8 < (1.08 : ℝ) ∧
    (4.52 : ℝ) < 1.949032e9 * (1 + 0.617134) / 6.957e8 ∧ 1.949032e9 * (1 + 0.617134) / 6.957e8 < (4.54 : ℝ) := by
  norm_num

/-- `GM` of the system (m³/s²), total mass 2.828 solar masses. -/
def GM : ℝ := 2.828 * 1.32712440018e20

theorem visviva_peri : (901e3 : ℝ) ^ 2 < GM * (2 / (1.949032e9 * (1 - 0.617134)) - 1 / 1.949032e9) ∧
    GM * (2 / (1.949032e9 * (1 - 0.617134)) - 1 / 1.949032e9) < (903e3 : ℝ) ^ 2 := by
  unfold GM; norm_num

theorem visviva_apo : (213e3 : ℝ) ^ 2 < GM * (2 / (1.949032e9 * (1 + 0.617134)) - 1 / 1.949032e9) ∧
    GM * (2 / (1.949032e9 * (1 + 0.617134)) - 1 / 1.949032e9) < (214e3 : ℝ) ^ 2 := by
  unfold GM; norm_num

theorem dadt : (-3.54 : ℝ) < 2 / 3 * (1.949032e9 / (0.322997448918 * 86400)) * (-2.4021e-12) * 3.15576e7 ∧
    2 / 3 * (1.949032e9 / (0.322997448918 * 86400)) * (-2.4021e-12) * 3.15576e7 < (-3.52 : ℝ) := by
  norm_num

/-- Masses in kg: 1.438 and 1.390 solar masses (GM_sun / G with G = 6.6743e-11). -/
theorem gw_power :
    (7.7e24 : ℝ) < 6.6743e-11 * (1.438 * 1.32712440018e20 / 6.6743e-11) * (1.390 * 1.32712440018e20 / 6.6743e-11) *
      2.4021e-12 / (3 * 1.949032e9 * (0.322997448918 * 86400)) ∧
    6.6743e-11 * (1.438 * 1.32712440018e20 / 6.6743e-11) * (1.390 * 1.32712440018e20 / 6.6743e-11) *
      2.4021e-12 / (3 * 1.949032e9 * (0.322997448918 * 86400)) < (7.8e24 : ℝ) := by
  norm_num

theorem solar_fraction : (0.0201 : ℝ) < 7.7e24 / 3.828e26 ∧ 7.8e24 / (3.828e26 : ℝ) < 0.0204 := by norm_num

theorem shift_30yr : (-38.7 : ℝ) < 1 / 2 * (-2.4021e-12) / (0.322997448918 * 86400) * (30 * 3.15576e7) ^ 2 ∧
    1 / 2 * (-2.4021e-12) / (0.322997448918 * 86400) * (30 * 3.15576e7) ^ 2 < (-38.5 : ℝ) := by
  norm_num

/-- Observed / predicted orbital decay (Weisberg & Huang 2016). -/
axiom decay_ratio : ℝ
axiom decay_ratio_bar : (pm 0.9983 0.0016).mem decay_ratio

theorem gr_within_two_sigma : (pm 0.9983 (2 * 0.0016)).mem 1 := by
  simp only [pm]; constructor <;> norm_num

theorem gr_just_outside_one_sigma : (pm 0.9983 0.0016).hi < 1 := by
  simp only [pm]; norm_num

end WikiPhysics.HulseTaylor
