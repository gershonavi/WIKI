import WikiPhysics.Basic

/-!
# Contact resistance (התנגדות מגע)

Checks of the derivations and worked numbers in the article.

Exact statements:
* `shell`: `R(μ) = ρ/(2πa) · arctan(μ/a)` has derivative `ρ/(2π(a²+μ²))` (the resistance of one confocal shell);
* `one_side`, `half_inside`: the value at `arctan = π/2` is `ρ/(4a)`; at `μ = a` it is half of that;
* `holm_force`: `a = √(F/(πH))` turns `ρ/(2a)` into `(ρ/2)·√(πH/F)`;
* `voltage_temperature`: `(L/2)(T² - T₀²) = V²/8` is the same as `V² = 4L(T² - T₀²)`;
* `sharvin_crossover`: `ρ/(2a) = 4ρl/(3πa²)` at `a = 8l/(3π)`;
* `transfer_length`: `cosh((ℓ-x)/L)` solves `V'' = V/L²` (first derivative checked twice).

Experiment (axioms):
* `V_Cu` with `V_Cu_bar`: tabulated melting voltage of a copper contact, 0.43 V (contact tables, e.g. Timsit 2012);
  `V_Ag` with `V_Ag_bar`: silver, 0.37 V. The tables give no uncertainty; the bars `±0.02 V` are **ours**.
* `copper_within_error_bar`, `silver_within_error_bar`: the relation with the Sommerfeld value `L = 2.443e-8 V²/K²`
  and the melting temperatures gives voltages inside the bars.
* `drude_outside_error_bar`: the classical Drude value `L = (3/2)(k/e)²` gives a copper voltage below the bar.

Not checked here: that confocal ellipsoids are equipotentials, the plastic law `A = F/H`, Greenwood's formula, the energy
balance behind the voltage–temperature relation, film resistances (quoted from a table).
-/

namespace WikiPhysics.ContactResistance

noncomputable section

/-! ## Constriction -/

theorem shell (ρ a μ : ℝ) (ha : a ≠ 0) :
    HasDerivAt (fun x => ρ / (2 * Real.pi * a) * Real.arctan (x / a)) (ρ / (2 * Real.pi) / (a ^ 2 + μ ^ 2)) μ := by
  have h1 : HasDerivAt (fun x : ℝ => x / a) (1 / a) μ := (hasDerivAt_id μ).div_const a
  have h2 := (h1.arctan).const_mul (ρ / (2 * Real.pi * a))
  have hpi := Real.pi_ne_zero
  have hs : a ^ 2 + μ ^ 2 ≠ 0 := by positivity
  have hs' : 1 + (μ / a) ^ 2 ≠ 0 := by positivity
  convert h2 using 1
  field_simp

theorem one_side (ρ a : ℝ) (ha : a ≠ 0) : ρ / (2 * Real.pi * a) * (Real.pi / 2) = ρ / (4 * a) := by
  have hpi := Real.pi_ne_zero
  first | (field_simp; ring) | field_simp

theorem half_inside (ρ a : ℝ) (ha : a ≠ 0) :
    ρ / (2 * Real.pi * a) * Real.arctan (a / a) = 1 / 2 * (ρ / (4 * a)) := by
  have hpi := Real.pi_ne_zero
  rw [div_self ha, Real.arctan_one]
  first | (field_simp; ring) | field_simp

theorem holm_force (ρ H F : ℝ) (hH : 0 < H) (hF : 0 < F) :
    ρ / (2 * Real.sqrt (F / (Real.pi * H))) = ρ / 2 * Real.sqrt (Real.pi * H / F) := by
  have hpi := Real.pi_pos
  have e : Real.pi * H / F = (F / (Real.pi * H))⁻¹ := by rw [inv_div]
  rw [e, Real.sqrt_inv]
  have : Real.sqrt (F / (Real.pi * H)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp

/-- copper, 1 N: `R² = (ρ/2)² π H / F` lies between `(0.51 mΩ)²` and `(0.53 mΩ)²`. -/
theorem copper_one_newton :
    (0.51e-3 : ℝ) ^ 2 < (1.7e-8 / 2) ^ 2 * (Real.pi * 1.18e9) ∧
    (1.7e-8 / 2 : ℝ) ^ 2 * (Real.pi * 1.18e9) < (0.53e-3 : ℝ) ^ 2 := by
  have h1 := Real.pi_gt_d4; have h2 := Real.pi_lt_d4
  constructor <;> nlinarith

theorem true_area : (8.4e-10 : ℝ) < 1 / 1.18e9 ∧ (1 / 1.18e9 : ℝ) < (8.5e-10 : ℝ) := by norm_num

theorem ten_spots : (0.416 : ℝ) < Real.sqrt 10 / 10 + 1 / 10 ∧ Real.sqrt 10 / 10 + 1 / 10 < (0.417 : ℝ) := by
  have h1 : (3.162 : ℝ) < Real.sqrt 10 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 10 < (3.163 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

/-! ## Heating -/

theorem voltage_temperature (L T T0 V : ℝ) :
    L / 2 * (T ^ 2 - T0 ^ 2) = V ^ 2 / 8 ↔ V ^ 2 = 4 * L * (T ^ 2 - T0 ^ 2) := by
  constructor <;> intro h <;> linarith

/-- contact voltage at hottest-point temperature `T`, with room temperature 293 K. -/
def Vc (L T : ℝ) : ℝ := 2 * Real.sqrt (L * (T ^ 2 - 293 ^ 2))

theorem Vc_bounds (L T lo hi : ℝ) (h0 : 0 ≤ lo) (h1 : 0 < hi)
    (hlo : (lo / 2) ^ 2 < L * (T ^ 2 - 293 ^ 2)) (hhi : L * (T ^ 2 - 293 ^ 2) < (hi / 2) ^ 2) :
    lo < Vc L T ∧ Vc L T < hi := by
  have a1 : lo / 2 < Real.sqrt (L * (T ^ 2 - 293 ^ 2)) := by
    rw [Real.lt_sqrt (by linarith)]; exact hlo
  have a2 : Real.sqrt (L * (T ^ 2 - 293 ^ 2)) < hi / 2 := by
    rw [Real.sqrt_lt' (by linarith)]; exact hhi
  unfold Vc
  generalize Real.sqrt (L * (T ^ 2 - 293 ^ 2)) = s at a1 a2 ⊢
  constructor <;> linarith

/-- Sommerfeld value of the Lorenz number, `(π²/3)(k/e)²`, is 2.443e-8 V²/K². -/
theorem lorenz_value : (2.442e-8 : ℝ) < Real.pi ^ 2 / 3 * (kB / e) ^ 2 ∧
    Real.pi ^ 2 / 3 * (kB / e) ^ 2 < (2.444e-8 : ℝ) := by
  have h1 := Real.pi_gt_d4; have h2 := Real.pi_lt_d4
  have p1 : (9.869 : ℝ) < Real.pi ^ 2 := by nlinarith
  have p2 : Real.pi ^ 2 < (9.8697 : ℝ) := by nlinarith
  have k1 : (7.4257e-9 : ℝ) < (kB / e) ^ 2 := by unfold kB e; norm_num
  have k2 : (kB / e) ^ 2 < (7.4259e-9 : ℝ) := by unfold kB e; norm_num
  constructor <;> nlinarith

axiom V_Cu : ℝ
axiom V_Cu_bar : (pm 0.43 0.02).mem V_Cu
axiom V_Ag : ℝ
axiom V_Ag_bar : (pm 0.37 0.02).mem V_Ag

theorem copper_within_error_bar : (pm 0.43 0.02).mem (Vc 2.443e-8 1358) := by
  have h := Vc_bounds 2.443e-8 1358 0.412 0.416 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  constructor
  · show (0.43 - 0.02 : ℝ) ≤ _; linarith [h.1]
  · show _ ≤ (0.43 + 0.02 : ℝ); linarith [h.2]

theorem silver_within_error_bar : (pm 0.37 0.02).mem (Vc 2.443e-8 1235) := by
  have h := Vc_bounds 2.443e-8 1235 0.373 0.377 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  constructor
  · show (0.37 - 0.02 : ℝ) ≤ _; linarith [h.1]
  · show _ ≤ (0.37 + 0.02 : ℝ); linarith [h.2]

/-- classical (Drude) Lorenz number `(3/2)(k/e)² = 1.114e-8`: the predicted copper voltage misses the measured one. -/
theorem drude_outside_error_bar : Vc 1.114e-8 1358 < V_Cu := by
  have h := Vc_bounds 1.114e-8 1358 0.27 0.29 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b : (0.43 - 0.02 : ℝ) ≤ V_Cu := V_Cu_bar.1
  linarith [h.2]

/-- 0.1 V heats the hottest point to about 434 K; 0.02 V to about 300 K. -/
theorem heating_examples :
    (433 : ℝ) ^ 2 < 293 ^ 2 + 0.1 ^ 2 / (4 * 2.443e-8) ∧ (293 : ℝ) ^ 2 + 0.1 ^ 2 / (4 * 2.443e-8) < (434.5 : ℝ) ^ 2 ∧
    (299 : ℝ) ^ 2 < 293 ^ 2 + 0.02 ^ 2 / (4 * 2.443e-8) ∧
    (293 : ℝ) ^ 2 + 0.02 ^ 2 / (4 * 2.443e-8) < (300.5 : ℝ) ^ 2 := by norm_num

theorem breaker : (2000 * 50e-6 : ℝ) = 0.1 ∧ (2000 ^ 2 * 50e-6 : ℝ) = 200 := by norm_num

/-! ## Crossover and transfer length -/

theorem sharvin_crossover (ρ l : ℝ) (hl : l ≠ 0) :
    ρ / (2 * (8 * l / (3 * Real.pi))) = 4 * ρ * l / (3 * Real.pi * (8 * l / (3 * Real.pi)) ^ 2) := by
  have hpi := Real.pi_ne_zero
  first | (field_simp; ring) | field_simp

theorem transfer_length (l L x : ℝ) :
    HasDerivAt (fun x => Real.cosh ((l - x) / L)) (-(1 / L) * Real.sinh ((l - x) / L)) x ∧
    HasDerivAt (fun x => -(1 / L) * Real.sinh ((l - x) / L)) (1 / L ^ 2 * Real.cosh ((l - x) / L)) x := by
  have h : HasDerivAt (fun x : ℝ => (l - x) / L) (-1 / L) x := ((hasDerivAt_id x).const_sub l).div_const L
  constructor
  · convert h.cosh using 1; ring
  · convert h.sinh.const_mul (-(1 / L)) using 1; ring

end

end WikiPhysics.ContactResistance
