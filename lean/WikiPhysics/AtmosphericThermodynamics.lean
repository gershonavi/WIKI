import WikiPhysics.Basic

/-!
# Atmospheric thermodynamics — dry lapse rate, Clausius–Clapeyron rate, Carnot hurricane

* Experimental axioms:
  - specific heat of dry air at constant pressure, c_p = 1004.7 J kg⁻¹ K⁻¹, with *our* bar ± 1
    (tabulated values 1003.5–1005.7 depending on temperature and source);
  - latent heat of vaporisation of water at 0 °C, L = 2.501 × 10⁶ J/kg ± 0.001 × 10⁶.
* Definitions: standard gravity g = 9.80665 m/s² (exact by convention);
  R_v = R/M_w = 461.52 J kg⁻¹ K⁻¹ (taken as given).
* Theorems:
  - `dry_lapse_within`: Γ_d = g/c_p ∈ [9.751, 9.771] K/km;
  - `standard_lapse_excluded`: the standard-atmosphere 6.5 K/km is not a dry adiabat;
  - `cc_rate_288`: d ln eₛ/dT = L/(R_v T²) ∈ [6.52, 6.54] % per K at 288 K, and
    `cc_rate_273` ∈ [7.25, 7.27] % per K at 273.15 K;
  - `eight_percent_excluded`: 8 % per K is outside both (it needs T ≈ 260 K);
  - `carnot_hurricane`: (300 − 200)/300 = 1/3.
  All are propagation of the bars; none derives c_p or L.
-/

namespace WikiPhysics.AtmosphericThermodynamics

def gStd : ℝ := 9.80665
def Rv : ℝ := 461.52

def cpBar : Bar := ⟨1004.7 - 1, 1004.7 + 1⟩
axiom cp : ℝ
axiom cp_measured : cpBar.mem cp

def LBar : Bar := ⟨2.500e6, 2.502e6⟩
axiom Lv : ℝ
axiom Lv_measured : LBar.mem Lv

/-- Dry adiabatic lapse rate in K/m. -/
theorem dry_lapse_within (c : ℝ) (hc : cpBar.mem c) :
    (0.009751 : ℝ) ≤ gStd / c ∧ gStd / c ≤ 0.009771 := by
  obtain ⟨h1, h2⟩ := hc
  have h1' : (1004.7 - 1 : ℝ) ≤ c := h1
  have h2' : c ≤ (1004.7 + 1 : ℝ) := h2
  have hpos : (0 : ℝ) < c := by linarith
  unfold gStd
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith

theorem standard_lapse_excluded (c : ℝ) (hc : cpBar.mem c) : gStd / c ≠ 0.0065 := by
  intro h; have := (dry_lapse_within c hc).1; rw [h] at this; norm_num at this

/-- Fractional growth rate of saturation vapour pressure at 288 K. -/
theorem cc_rate_288 (L : ℝ) (hL : LBar.mem L) :
    (0.0652 : ℝ) ≤ L / (Rv * 288 ^ 2) ∧ L / (Rv * 288 ^ 2) ≤ 0.0654 := by
  obtain ⟨h1, h2⟩ := hL
  have h1' : (2.500e6 : ℝ) ≤ L := h1
  have h2' : L ≤ (2.502e6 : ℝ) := h2
  have hpos : (0 : ℝ) < Rv * 288 ^ 2 := by unfold Rv; norm_num
  constructor
  · rw [le_div_iff₀ hpos]; unfold Rv; nlinarith
  · rw [div_le_iff₀ hpos]; unfold Rv; nlinarith

theorem cc_rate_273 (L : ℝ) (hL : LBar.mem L) :
    (0.0725 : ℝ) ≤ L / (Rv * 273.15 ^ 2) ∧ L / (Rv * 273.15 ^ 2) ≤ 0.0727 := by
  obtain ⟨h1, h2⟩ := hL
  have h1' : (2.500e6 : ℝ) ≤ L := h1
  have h2' : L ≤ (2.502e6 : ℝ) := h2
  have hpos : (0 : ℝ) < Rv * 273.15 ^ 2 := by unfold Rv; norm_num
  constructor
  · rw [le_div_iff₀ hpos]; unfold Rv; nlinarith
  · rw [div_le_iff₀ hpos]; unfold Rv; nlinarith

theorem eight_percent_excluded (L : ℝ) (hL : LBar.mem L) :
    L / (Rv * 288 ^ 2) ≠ 0.08 ∧ L / (Rv * 273.15 ^ 2) ≠ 0.08 := by
  constructor
  · intro h; have := (cc_rate_288 L hL).2; rw [h] at this; norm_num at this
  · intro h; have := (cc_rate_273 L hL).2; rw [h] at this; norm_num at this

theorem carnot_hurricane : ((300 : ℝ) - 200) / 300 = 1 / 3 := by norm_num

end WikiPhysics.AtmosphericThermodynamics
