import WikiPhysics.Basic

/-!
# Carnot cycle (מחזור קרנו)

Checks of the derivations and worked numbers in the article.

Exact derivations:
* `isothermal_work`: `∫_{V₁}^{V₂} nRT/V dV = nRT ln(V₂/V₁)` (work of an isothermal stage);
* `adiabat_ratio`: for a monatomic ideal gas the adiabats obey `T³V² = const`
  (`TV^{2/3} = const`); if `T_H³V₂² = T_C³V₃²` and `T_H³V₁² = T_C³V₄²` then
  `V₃/V₄ = V₂/V₁` (stated as `V₃V₁ = V₂V₄`);
* `carnot_efficiency`: with `Q_H = nRT_H L`, `Q_C = nRT_C L`, `L > 0`,
  `1 − Q_C/Q_H = 1 − T_C/T_H`, and `entropy_balance`: `Q_H/T_H = Q_C/T_C`;
* `carnot_theorem_step`: if an engine had efficiency `ηX > ηC` and drove a reversed Carnot
  engine, the net heat pumped from cold to hot `W/ηC − Q` would be positive with no work
  input (a violation of the Clausius statement);
* `cop_relation`: `COP_heat pump = COP_refrigerator + 1 = 1/η`.

Worked numbers (1 mol, 500 K / 300 K, 10 L → 20 L):
* `QH_value`: `Q_H = 8.314·500·ln 2 ∈ (2881, 2882)` J; `QC_value`: `Q_C ∈ (1728, 1729)` J;
  `eta_value`: `η = 2/5`; `V3_value`: `V₃² = 400·(5/3)³ ∈ (43.03², 43.04²)` L²;
* `cop_fridge`, `cop_pump`: `273.15/25 ∈ (10.92, 10.93)`, `293.15/20 ∈ (14.65, 14.66)`;
* `carnot_plant`, `ca_plant`: for `T_H = 838 K`, `T_C = 298 K`, the Carnot limit lies in
  `(0.644, 0.645)` and the Curzon–Ahlborn value `1 − √(T_C/T_H)` in `(0.403, 0.404)`.

Experiment (one axiom):
* `eta_obs`: the reported efficiency of the West Thurrock coal-fired plant (UK), 0.36, as quoted
  by Curzon and Ahlborn (1975) — value from memory. The bar `[0.35, 0.37]` is **ours**.
* `obs_below_carnot`: the observed efficiency is below the Carnot limit (second law);
  `ca_close_to_obs`: the Curzon–Ahlborn value is within 0.06 of it.
-/

namespace WikiPhysics.CarnotCycle

noncomputable section

theorem isothermal_work (n R T V1 V2 : ℝ) (h1 : 0 < V1) (h2 : 0 < V2) :
    ∫ V in V1..V2, n * R * T / V = n * R * T * Real.log (V2 / V1) := by
  simp only [div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos h1 h2, div_eq_mul_inv]

theorem adiabat_ratio (TH TC V1 V2 V3 V4 : ℝ) (hH : 0 < TH) (hC : 0 < TC)
    (h1p : 0 < V1) (h2p : 0 < V2) (h3p : 0 < V3) (h4p : 0 < V4)
    (h1 : TH ^ 3 * V2 ^ 2 = TC ^ 3 * V3 ^ 2) (h2 : TH ^ 3 * V1 ^ 2 = TC ^ 3 * V4 ^ 2) :
    V3 * V1 = V2 * V4 := by
  have hk : TH ^ 3 * TC ^ 3 * ((V2 * V4) ^ 2 - (V3 * V1) ^ 2) = 0 := by
    linear_combination (TC ^ 3 * V4 ^ 2) * h1 - (TC ^ 3 * V3 ^ 2) * h2
  have hne : TH ^ 3 * TC ^ 3 ≠ 0 := by positivity
  have hsq : (V2 * V4) ^ 2 - (V3 * V1) ^ 2 = 0 := by
    rcases mul_eq_zero.mp hk with h | h
    · exact absurd h hne
    · exact h
  have hf : (V2 * V4 - V3 * V1) * (V2 * V4 + V3 * V1) = 0 := by linear_combination hsq
  have hpos : 0 < V2 * V4 + V3 * V1 := by positivity
  rcases mul_eq_zero.mp hf with h | h
  · linarith
  · linarith

theorem carnot_efficiency (n R TH TC L : ℝ) (hn : 0 < n) (hR : 0 < R) (hH : 0 < TH)
    (hL : 0 < L) : 1 - (n * R * TC * L) / (n * R * TH * L) = 1 - TC / TH := by
  have h1 : n ≠ 0 := hn.ne'
  have h2 : R ≠ 0 := hR.ne'
  have h3 : TH ≠ 0 := hH.ne'
  have h4 : L ≠ 0 := hL.ne'
  first | (field_simp; ring) | field_simp

theorem entropy_balance (n R TH TC L : ℝ) (hH : 0 < TH) (hC : 0 < TC) :
    (n * R * TH * L) / TH = (n * R * TC * L) / TC := by
  have h3 : TH ≠ 0 := hH.ne'
  have h4 : TC ≠ 0 := hC.ne'
  first | (field_simp; ring) | field_simp

theorem carnot_theorem_step (Q ηX ηC : ℝ) (hQ : 0 < Q) (hC : 0 < ηC) (h : ηC < ηX) :
    0 < ηX * Q / ηC - Q := by
  have : Q < ηX * Q / ηC := by
    rw [lt_div_iff₀ hC]; nlinarith
  linarith

theorem cop_relation (TH TC : ℝ) (hH : 0 < TH) (hlt : TC < TH) :
    TH / (TH - TC) = TC / (TH - TC) + 1 ∧ TH / (TH - TC) = 1 / (1 - TC / TH) := by
  have hd : TH - TC ≠ 0 := by linarith
  have hH' : TH ≠ 0 := hH.ne'
  have hq : TC / TH < 1 := (div_lt_one hH).mpr hlt
  have hd2 : 1 - TC / TH ≠ 0 := (by linarith : (0:ℝ) < 1 - TC / TH).ne'
  constructor
  · first | (field_simp; ring) | field_simp
  · first | (field_simp; ring) | field_simp

theorem QH_value : (2881 : ℝ) < 8.314 * 500 * Real.log 2 ∧ 8.314 * 500 * Real.log 2 < 2882 := by
  have a := Real.log_two_gt_d9
  have b := Real.log_two_lt_d9
  constructor <;> nlinarith

theorem QC_value : (1728 : ℝ) < 8.314 * 300 * Real.log 2 ∧ 8.314 * 300 * Real.log 2 < 1729 := by
  have a := Real.log_two_gt_d9
  have b := Real.log_two_lt_d9
  constructor <;> nlinarith

theorem eta_value : (1 : ℝ) - 300 / 500 = 2 / 5 := by norm_num

theorem V3_value : (43.03 : ℝ) ^ 2 < 400 * (5 / 3) ^ 3 ∧ 400 * ((5 : ℝ) / 3) ^ 3 < 43.04 ^ 2 := by
  norm_num

theorem cop_fridge : (10.92 : ℝ) < 273.15 / 25 ∧ (273.15 : ℝ) / 25 < 10.93 := by norm_num

theorem cop_pump : (14.65 : ℝ) < 293.15 / 20 ∧ (293.15 : ℝ) / 20 < 14.66 := by norm_num

/-- Carnot limit for 838 K / 298 K. -/
def eta_C : ℝ := 1 - 298 / 838

/-- Curzon–Ahlborn efficiency at maximum power. -/
def eta_CA : ℝ := 1 - Real.sqrt (298 / 838)

theorem carnot_plant : (0.644 : ℝ) < eta_C ∧ eta_C < 0.645 := by
  unfold eta_C; norm_num

theorem ca_plant : (0.403 : ℝ) < eta_CA ∧ eta_CA < 0.404 := by
  unfold eta_CA
  have h1 : (0.596 : ℝ) < Real.sqrt (298 / 838) := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h2 : Real.sqrt (298 / 838) < (0.597 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  constructor <;> linarith

/-- Reported efficiency of the West Thurrock plant. -/
axiom eta_obs : ℝ
/-- Our bar around the reported 0.36. -/
axiom eta_obs_bar : (0.35 : ℝ) ≤ eta_obs ∧ eta_obs ≤ 0.37

theorem obs_below_carnot : eta_obs < eta_C := by
  have := carnot_plant; have := eta_obs_bar; linarith

theorem ca_close_to_obs : |eta_CA - eta_obs| < 0.06 := by
  have := ca_plant; have := eta_obs_bar
  rw [abs_lt]; constructor <;> linarith

end

end WikiPhysics.CarnotCycle
