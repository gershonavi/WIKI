import WikiPhysics.Basic

/-!
# Entropy production (ייצור אנטרופיה)

Checks of the derivations and worked numbers in the article.

Exact statements:
* `heat_flow_nonneg`: heat flowing from `T₁` to `T₂ < T₁` produces entropy `Q (T₁-T₂)/(T₁T₂) ≥ 0`;
* `kelvin`, `clausius`: with non-negative production, a machine that only turns heat of one reservoir into
  work, or only moves heat from cold to hot, is impossible;
* `stodola_engine`, `stodola_fridge`: `P = Q_H(1 - T_C/T_H) - T_C S_i` and the refrigerator analogue;
* `heating_nonneg`: heating from `T₁` to `T₂` with one reservoir at `T₂` produces entropy `≥ 0`;
* `onsager_bound`: `L₁₁X₁² + 2L₁₂X₁X₂ + L₂₂X₂² ≥ 0` for all forces implies `L₁₂² ≤ L₁₁L₂₂` (for `L₁₁ > 0`);
* `minimum_production`: the production of the two-link example is smallest at the steady state;
* `fluctuation_ratio`: ratio of the probabilities of `r` and `N - r` forward steps is `(p/q)^(2r-N)`.

Numbers: copper bar, the 1000 W engine, the refrigerator, `R ln 2`, Landauer heat, the Markov ring, Earth.

Experiment (one axiom):
* `eta_plant` with `eta_plant_bar`: efficiency of a classical coal-fired plant (West Thurrock, 565/25 °C,
  about 36%, as quoted by Curzon and Ahlborn 1975; from memory). The bar ±0.02 is **ours**.
* `carnot_outside_error_bar`: the reversible efficiency 0.644 is excluded;
* `plant_produces_entropy`: for every efficiency in the bar the entropy produced per joule is
  between 0.88 and 1.03 mJ/K. The maximum-power model (0.404) is also outside our bar, only closer.

Not checked here: Onsager's symmetry itself, and the values of logarithms of temperature ratios
(371.6, 407.9, 779.5 J/K and the step sums 68.3, 35.3, 12.0 J/K).
-/

namespace WikiPhysics.EntropyProduction

noncomputable section

theorem heat_flow_nonneg (Q T1 T2 : ℝ) (hQ : 0 ≤ Q) (h2 : 0 < T2) (h12 : T2 ≤ T1) :
    Q * (1 / T2 - 1 / T1) = Q * (T1 - T2) / (T1 * T2) ∧ 0 ≤ Q * (T1 - T2) / (T1 * T2) := by
  have h1 : 0 < T1 := lt_of_lt_of_le h2 h12
  constructor
  · have := h1.ne'
    have := h2.ne'
    field_simp
  · exact div_nonneg (mul_nonneg hQ (by linarith)) (mul_pos h1 h2).le

/-- One reservoir at `T`, heat `Q` taken from it and turned completely into work: `S_i = -Q/T`. -/
theorem kelvin (Q T Si : ℝ) (hT : 0 < T) (hS : 0 ≤ Si) (h : Si = -(Q / T)) : Q ≤ 0 := by
  by_contra hn
  push_neg at hn
  have := div_pos hn hT
  linarith

/-- Heat `Q` moved from cold `Tc` to hot `Th` without work: `S_i = Q/Th - Q/Tc`. -/
theorem clausius (Q Tc Th Si : ℝ) (hc : 0 < Tc) (hch : Tc < Th) (hS : 0 ≤ Si)
    (h : Si = Q / Th - Q / Tc) : Q ≤ 0 := by
  by_contra hn
  push_neg at hn
  have : Q / Th < Q / Tc := div_lt_div_of_pos_left hn hc hch
  linarith

theorem stodola_engine (P QH QC TH TC Si : ℝ) (hH : 0 < TH) (hC : 0 < TC) (h1 : P = QH - QC)
    (h2 : Si = QC / TC - QH / TH) : P = QH * (1 - TC / TH) - TC * Si := by
  have := hH.ne'
  have := hC.ne'
  rw [h1, h2]
  field_simp
  ring

theorem stodola_fridge (P QH QC TH TC Si : ℝ) (hH : 0 < TH) (hC : 0 < TC) (h1 : P = QH - QC)
    (h2 : Si = QH / TH - QC / TC) : P = QC * (TH / TC - 1) + TH * Si := by
  have := hH.ne'
  have := hC.ne'
  rw [h1, h2]
  field_simp
  ring

theorem heating_nonneg (T1 T2 : ℝ) (h1 : 0 < T1) (h2 : 0 < T2) :
    0 ≤ Real.log (T2 / T1) - (T2 - T1) / T2 := by
  have h := Real.one_sub_inv_le_log_of_pos (div_pos h2 h1)
  have e : 1 - (T2 / T1)⁻¹ = (T2 - T1) / T2 := by
    have := h1.ne'
    have := h2.ne'
    rw [inv_div]
    field_simp
  linarith

theorem onsager_bound (L11 L12 L22 : ℝ) (hpos : 0 < L11)
    (h : ∀ X1 X2 : ℝ, 0 ≤ L11 * X1 ^ 2 + 2 * L12 * X1 * X2 + L22 * X2 ^ 2) : L12 ^ 2 ≤ L11 * L22 := by
  have h1 := h (-L12) L11
  have h2 : L11 * (-L12) ^ 2 + 2 * L12 * (-L12) * L11 + L22 * L11 ^ 2 = L11 * (L11 * L22 - L12 ^ 2) := by
    ring
  rw [h2] at h1
  have := nonneg_of_mul_nonneg_right h1 hpos
  linarith

theorem minimum_production (L y y1 y2 : ℝ) (hL : 0 < L) :
    L * ((y1 + y2) / 2 - y1) ^ 2 + L * (y2 - (y1 + y2) / 2) ^ 2
      ≤ L * (y - y1) ^ 2 + L * (y2 - y) ^ 2 := by
  have key : L * (y - y1) ^ 2 + L * (y2 - y) ^ 2
      - (L * ((y1 + y2) / 2 - y1) ^ 2 + L * (y2 - (y1 + y2) / 2) ^ 2)
      = 2 * L * (y - (y1 + y2) / 2) ^ 2 := by ring
  have : 0 ≤ 2 * L * (y - (y1 + y2) / 2) ^ 2 := by positivity
  linarith

/-- With `r = k + m` forward and `k` backward steps against the reverse. -/
theorem fluctuation_ratio (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (k m : ℕ) :
    (p ^ (k + m) * q ^ k) / (p ^ k * q ^ (k + m)) = (p / q) ^ m := by
  have h1 := (pow_pos hp k).ne'
  have h2 := (pow_pos hq k).ne'
  have h3 := (pow_pos hq m).ne'
  rw [pow_add, pow_add, div_pow]
  field_simp

/-! ## Numbers -/

theorem copper_bar : (400 * 1e-4 * 100 / 1 : ℝ) = 4 ∧ 0.0033 < (4 * (1 / 300 - 1 / 400) : ℝ) ∧
    (4 * (1 / 300 - 1 / 400) : ℝ) < 0.0034 := by norm_num

theorem engine_example : (1000 * (1 - 300 / 800) : ℝ) = 625 ∧ (300 * (600 / 300 - 1000 / 800) : ℝ) = 225 := by
  norm_num

theorem fridge_example : 11.1 < (100 * (298 / 268 - 1) : ℝ) ∧ (100 * (298 / 268 - 1) : ℝ) < 11.2 ∧
    28.8 < (298 * (140 / 298 - 100 / 268) : ℝ) ∧ (298 * (140 / 298 - 100 / 268) : ℝ) < 28.9 := by norm_num

theorem free_expansion : 5.76 < 8.314462618 * Real.log 2 ∧ 8.314462618 * Real.log 2 < 5.77 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  constructor <;> linarith

theorem landauer : 2.87e-21 < 1.380649e-23 * 300 * Real.log 2 ∧ 1.380649e-23 * 300 * Real.log 2 < 2.88e-21 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  constructor <;> norm_num <;> linarith

theorem ring_rate : 0.231 < 1 / 3 * Real.log 2 ∧ 1 / 3 * Real.log 2 < 0.2311 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  constructor <;> linarith

theorem earth : 0.89 < (240 * (1 / 255 - 1 / 5772) : ℝ) ∧ (240 * (1 / 255 - 1 / 5772) : ℝ) < 0.90 ∧
    1.19 < (4 / 3 * 240 * (1 / 255 - 1 / 5772) : ℝ) ∧ (4 / 3 * 240 * (1 / 255 - 1 / 5772) : ℝ) < 1.20 := by
  norm_num

/-! ## A real power plant -/

axiom eta_plant : ℝ
/-- Our bar, see the header. -/
axiom eta_plant_bar : (pm 0.36 0.02).mem eta_plant

theorem carnot_outside_error_bar : eta_plant < 1 - 298 / 838 := by
  have h : eta_plant ≤ (0.36 + 0.02 : ℝ) := eta_plant_bar.2
  have h2 : (0.36 + 0.02 : ℝ) < 1 - 298 / 838 := by norm_num
  linarith

theorem plant_produces_entropy :
    0.88e-3 < (1 - eta_plant) / 298 - 1 / 838 ∧ (1 - eta_plant) / 298 - 1 / 838 < 1.03e-3 := by
  have h1 : (0.36 - 0.02 : ℝ) ≤ eta_plant := eta_plant_bar.1
  have h2 : eta_plant ≤ (0.36 + 0.02 : ℝ) := eta_plant_bar.2
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

theorem maximum_power_model : 0.403 < 1 - Real.sqrt (298 / 838) ∧ 1 - Real.sqrt (298 / 838) < 0.404 := by
  have a1 : 0.596 < Real.sqrt (298 / 838) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have a2 : Real.sqrt (298 / 838) < 0.597 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

end

end WikiPhysics.EntropyProduction
