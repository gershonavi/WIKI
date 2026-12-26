import WikiPhysics.Basic

/-!
# Clausius–Clapeyron relation (משוואת קלאוזיוס–קלפיירון)

* **Measured values (axioms).** For water at its saturation point near 100 °C
  (`T = 373.15 K`, `P = 101.42 kPa`, `v_f = 0.001043 m³/kg`, taken as definitions):
  - latent heat `h_fg = 2256.4 ± 0.5 kJ/kg` and vapour specific volume
    `v_g = 1.6720 ± 0.0005 m³/kg` (steam-table values; the bars are ours);
  - the slope of the saturation curve `dP/dT = 3.62 ± 0.02 kPa/K`. This "measured" slope is our
    own reading of the steam tables (central difference between 95 °C and 105 °C, 3.629, with a
    curvature correction of about −0.02); the bar is ours.
* **Theory vs experiment.**
  - `clapeyron_within_error_bar`: the exact Clapeyron equation `dP/dT = h_fg/(T (v_g − v_f))`
    gives a value inside the bar of the measured slope;
  - `ideal_gas_outside_error_bar`: the Clausius–Clapeyron approximation `dP/dT = L M P/(R T²)`
    (ideal-gas vapour, liquid volume neglected) gives less than 3.565 kPa/K, below the lower end 3.60 of the bar:
    at 1 atm the 1.6 % non-ideality of steam is visible.
* **Exact algebra and calculus.**
  - `clapeyron_from_mu`: from `−s_α dT + v_α dP = −s_β dT + v_β dP` with `v_α ≠ v_β`,
    `dP/dT = (s_β − s_α)/(v_β − v_α)`;
  - `ideal_gas_slope`: with `Δv = RT/P`, `L/(T Δv) = L P/(R T²)`;
  - `integrated_form_deriv`: `d/dT (−L/(R T)) = L/(R T²)`, so `ln P = −L/(RT) + C` solves it.
* **Numbers.** Melting-curve slope of ice `333550/(273.15 (1/999.84 − 1/916.7)) ∈
  (−1.3465, −1.3455) × 10⁷ Pa/K`; skate example `(70 · 9.81/10⁻⁴)/1.346 × 10⁷ ∈ (0.51, 0.52)` K;
  the "7 % per kelvin" `2.5 × 10⁶/(461.5 · 273.15²) ∈ (0.0726, 0.0727)`.
* **Not checked.** The exponentials and logarithms in the boiling-point examples (71 °C,
  97.3 °C, 120.8 °C, 48.2 kPa), the Magnus coefficients, and the fitted 42.3 kJ/mol.
-/

namespace WikiPhysics.ClausiusClapeyron
open WikiPhysics Real

noncomputable section

/-! ## Derivation -/

theorem clapeyron_from_mu (sa sb va vb dT dP : ℝ) (hv : vb - va ≠ 0) (hT : dT ≠ 0)
    (h : -sa * dT + va * dP = -sb * dT + vb * dP) : dP / dT = (sb - sa) / (vb - va) := by
  rw [div_eq_div_iff hT hv]
  linear_combination -1 * h

theorem ideal_gas_slope (L T P R : ℝ) (hT : T ≠ 0) (hP : P ≠ 0) (hR : R ≠ 0) :
    L / (T * (R * T / P)) = L * P / (R * T ^ 2) := by
  first | (field_simp; ring) | field_simp

theorem integrated_form_deriv (L R T : ℝ) (hT : T ≠ 0) :
    HasDerivAt (fun T => -L / (R * T)) (L / (R * T ^ 2)) T := by
  have h := ((hasDerivAt_id' T).inv hT).const_mul (-L / R)
  have e : (fun T : ℝ => -L / (R * T)) = fun T => -L / R * T⁻¹ := by
    funext x; ring
  rw [e]
  convert h using 1
  first | (field_simp; ring) | field_simp | ring

/-! ## Steam at 100 °C -/

def T100 : ℝ := 373.15
def vf : ℝ := 0.001043
def P100 : ℝ := 101.42

/-- Latent heat of vaporization at 100 °C, kJ/kg. -/
axiom hfg : ℝ
axiom hfg_bar : (pm 2256.4 0.5).mem hfg
/-- Specific volume of saturated vapour at 100 °C, m³/kg. -/
axiom vg : ℝ
axiom vg_bar : (pm 1.6720 0.0005).mem vg
/-- Slope of the saturation curve at 100 °C, kPa/K (our reading of the tables). -/
axiom slope : ℝ
axiom slope_bar : (pm 3.62 0.02).mem slope

/-- Clapeyron prediction, kPa/K (kJ/kg divided by K · m³/kg). -/
def clapeyron : ℝ := hfg / (T100 * (vg - vf))

theorem clapeyron_within_error_bar : (pm 3.62 0.02).mem clapeyron := by
  obtain ⟨l1, l2⟩ := hfg_bar
  obtain ⟨g1, g2⟩ := vg_bar
  simp only [pm] at l1 l2 g1 g2
  show 3.62 - 0.02 ≤ clapeyron ∧ clapeyron ≤ 3.62 + 0.02
  have hd : 0 < T100 * (vg - vf) := by unfold T100 vf; nlinarith
  unfold clapeyron
  constructor
  · rw [le_div_iff₀ hd]; unfold T100 vf; nlinarith
  · rw [div_le_iff₀ hd]; unfold T100 vf; nlinarith

/-- Ideal-gas (Clausius–Clapeyron) prediction, kPa/K: `h_fg [J/kg] · M · P / (R T²)`. -/
def ideal : ℝ := hfg * 1000 * 0.018015 * P100 / (8.314462618 * T100 ^ 2)

theorem ideal_gas_outside_error_bar : ideal < 3.565 ∧ ideal < 3.62 - 0.02 := by
  obtain ⟨l1, l2⟩ := hfg_bar
  simp only [pm] at l1 l2
  have h : ideal < 3.565 := by
    unfold ideal T100 P100
    rw [div_lt_iff₀ (by norm_num)]; nlinarith
  exact ⟨h, by linarith⟩

/-! ## Melting of ice, skating, and the 7 % rule -/

theorem ice_slope :
    (-1.3465e7 : ℝ) < 333550 / (273.15 * (1 / 999.84 - 1 / 916.7)) ∧
    (333550 : ℝ) / (273.15 * (1 / 999.84 - 1 / 916.7)) < -1.3455e7 := by
  constructor <;> norm_num

theorem skate_shift :
    (0.51 : ℝ) < 70 * 9.81 / 1e-4 / 1.346e7 ∧ (70 : ℝ) * 9.81 / 1e-4 / 1.346e7 < 0.52 := by
  constructor <;> norm_num

theorem seven_percent :
    (0.0726 : ℝ) < 2.5e6 / (461.5 * 273.15 ^ 2) ∧ (2.5e6 : ℝ) / (461.5 * 273.15 ^ 2) < 0.0727 := by
  constructor <;> norm_num

end

end WikiPhysics.ClausiusClapeyron
