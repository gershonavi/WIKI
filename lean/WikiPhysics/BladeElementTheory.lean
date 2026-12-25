import WikiPhysics.Basic

/-!
# Blade element theory (תורת אלמנט הלהב)

Worked example: the two-bladed Durand model propeller (D = 3 ft, pitch 2.1 ft)
at V = 40 mph, n = 1800 rpm, in standard air ρ = 0.002378 slug/ft³ (as in
Weick's textbook example).  English units are kept so the numbers match the
article.

Experimental values (Durand's wind-tunnel test): thrust 7.77 lb, power
1.073 hp, efficiency 0.771.  **No uncertainty is published**, so the bars
below are *our* ±5 % bars, chosen to express "agreement at the 5 % level".
With those bars:
* the blade-element thrust (7.43 lb) is *within* the bar (it is 4.5 % low);
* the blade-element power (0.954 hp, 11 % low) and efficiency (0.830, 8 %
  high) are *excluded* — the known failure of the simple theory;
* momentum (Froude) theory gives an upper bound `η_ideal > 0.94`, and every
  efficiency in the measured bar respects it.

The grading-curve ordinates read from the figure (Simpson ordinates) and the
torque integral 0.340 are inputs from the worked example.

Exact algebra: the element-efficiency bound `tan φ/tan(φ+γ) ≤ (1-sin γ)/(1+sin γ)`,
written with `t = tan φ`, `g = tan γ`, `k = tan(45° - γ/2)` (so `2kg = 1 - k²`).
-/

namespace WikiPhysics.BladeElementTheory

open WikiPhysics

def rho : ℝ := 0.002378
noncomputable def V : ℝ := 40 * 5280 / 3600
def n : ℝ := 30
def B : ℝ := 2

/-- Simpson's rule with ten intervals of 0.15 ft on the thrust-grading ordinates. -/
noncomputable def simpsonThrust : ℝ :=
  0.15 / 3 * (0 + 4 * (0 + 0.253 + 0.863 + 1.120 + 0.912)
    + 2 * (0.038 + 0.600 + 1.050 + 1.091) + 0)
def torqueIntegral : ℝ := 0.340

theorem simpson_value : simpsonThrust = 0.9075 := by
  unfold simpsonThrust; norm_num

noncomputable def thrustBET : ℝ := 1/2 * rho * V ^ 2 * B * simpsonThrust
noncomputable def torqueBET : ℝ := 1/2 * rho * V ^ 2 * B * torqueIntegral
noncomputable def powerHP : ℝ := 2 * Real.pi * n * torqueBET / 550
noncomputable def effBET : ℝ := thrustBET * V / (2 * Real.pi * n * torqueBET)

theorem thrust_value : (7.42:ℝ) < thrustBET ∧ thrustBET < 7.43 := by
  unfold thrustBET rho V B; rw [simpson_value]; constructor <;> norm_num

/-! ## Experimental values (our ±5 % bars) -/
def thrust_bar : Bar := ⟨7.77 * 0.95, 7.77 * 1.05⟩
def power_bar : Bar := ⟨1.073 * 0.95, 1.073 * 1.05⟩
def eff_bar : Bar := ⟨0.771 * 0.95, 0.771 * 1.05⟩
axiom thrust_meas : ℝ
axiom thrust_meas_bar : thrust_bar.mem thrust_meas
axiom eff_meas : ℝ
axiom eff_meas_bar : eff_bar.mem eff_meas

theorem thrust_within_error_bar : thrust_bar.mem thrustBET := by
  obtain ⟨h1, h2⟩ := thrust_value
  unfold thrust_bar
  constructor <;> norm_num <;> linarith

lemma torque_value : torqueBET = 1/2 * 0.002378 * (40 * 5280 / 3600) ^ 2 * 2 * 0.340 := by
  unfold torqueBET rho V B torqueIntegral; ring

/-- Simple BET power (≈ 0.954 hp) is below the 5 % bar around 1.073 hp. -/
theorem power_excluded : powerHP < power_bar.lo := by
  have hp := Real.pi_lt_d2
  unfold powerHP power_bar n
  rw [torque_value]
  show 2 * Real.pi * 30 * (1/2 * 0.002378 * (40 * 5280 / 3600) ^ 2 * 2 * 0.340) / 550 < 1.073 * 0.95
  nlinarith [Real.pi_pos]

/-- Simple BET efficiency (≈ 0.830) is above the 5 % bar around 0.771. -/
theorem efficiency_excluded : eff_bar.hi < effBET := by
  have hp := Real.pi_lt_d2
  have hpos := Real.pi_pos
  have hrw : effBET = 0.9075 * (40 * 5280 / 3600) / (2 * Real.pi * 30 * 0.340) := by
    unfold effBET thrustBET torqueBET rho V n B torqueIntegral
    rw [simpson_value]
    field_simp
    ring
  rw [hrw]
  unfold eff_bar
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

/-- Froude (actuator-disk) ideal efficiency `2/(1+√(1+C_T))`, with
`C_T = T/(½ρV²A)` and `A = π (1.5 ft)²`. -/
noncomputable def CT : ℝ := thrustBET / (1/2 * rho * V ^ 2 * (Real.pi * 1.5 ^ 2))
noncomputable def etaFroude : ℝ := 2 / (1 + Real.sqrt (1 + CT))

lemma CT_lt : CT < 0.26 := by
  have hp := Real.pi_gt_d2
  have hT := thrust_value.2
  have hq : (1/2 * rho * V ^ 2) = 1/2 * 0.002378 * (40 * 5280 / 3600) ^ 2 := by
    unfold rho V; ring
  unfold CT
  rw [← mul_assoc, hq, div_lt_iff₀ (by positivity)]
  nlinarith

theorem froude_gt : (0.94:ℝ) < etaFroude := by
  have hc := CT_lt
  have hT := thrust_value.1
  have hCTpos : 0 < CT := by
    unfold CT; apply div_pos (by linarith); unfold rho V; positivity
  have hs : Real.sqrt (1 + CT) < 1.1225 := by
    rw [Real.sqrt_lt' (by norm_num)]; nlinarith
  have hs0 : 0 ≤ Real.sqrt (1 + CT) := Real.sqrt_nonneg _
  unfold etaFroude
  rw [lt_div_iff₀ (by linarith)]
  nlinarith

/-- Every efficiency inside the measured bar is below the momentum-theory bound. -/
theorem measured_below_froude : eff_meas < etaFroude := by
  have := eff_meas_bar.2
  have h2 := froude_gt
  unfold eff_bar at this
  norm_num at this
  linarith

/-! ## Exact algebra -/

/-- Element efficiency bound: with `t = tan φ > 0`, `g = tan γ`,
`k ∈ (0,1]`, `2kg = 1 - k²` (i.e. `k = tan(45° - γ/2)`),
`t(1 - t g)/(t + g) ≤ k²`, i.e. `tan φ / tan(φ+γ) ≤ (1-sin γ)/(1+sin γ)`. -/
theorem element_efficiency_max (t g k : ℝ) (ht : 0 < t) (hk : 0 < k) (hk1 : k ≤ 1)
    (hg : 2 * k * g = 1 - k ^ 2) :
    t * (1 - t * g) / (t + g) ≤ k ^ 2 := by
  have hg0 : 0 ≤ g := by nlinarith
  have hpos : 0 < t + g := by linarith
  rw [div_le_iff₀ hpos]
  have key : 2 * k * (k ^ 2 * (t + g) - t * (1 - t * g)) = (1 - k ^ 2) * (t - k) ^ 2 := by
    linear_combination (k ^ 2 + t ^ 2) * hg
  have h1 : 0 ≤ (1 - k ^ 2) * (t - k) ^ 2 := by
    apply mul_nonneg _ (sq_nonneg _); nlinarith
  nlinarith

/-- Equality at the optimum `t = k`. -/
theorem element_efficiency_opt (g k : ℝ) (hk : 0 < k) (hg : 2 * k * g = 1 - k ^ 2) :
    k * (1 - k * g) / (k + g) = k ^ 2 := by
  have h2 : 2 * k * (k + g) = 1 + k ^ 2 := by linear_combination hg
  have hpos : 0 < k + g := by nlinarith [sq_nonneg k]
  rw [div_eq_iff hpos.ne']
  linear_combination (-k) * hg

/-- Actuator disk: momentum `T = ṁ w` and energy `T(V+v) = ṁ w (V + w/2)`
give `v = w/2` (half the slipstream speed-up occurs ahead of the disk). -/
theorem half_velocity_at_disk (mdot w V v : ℝ) (hm : mdot ≠ 0) (hw : w ≠ 0)
    (h : mdot * w * (V + v) = mdot * w * (V + w / 2)) : v = w / 2 := by
  have : mdot * w ≠ 0 := mul_ne_zero hm hw
  have := mul_left_cancel₀ this h
  linarith

/-- Hover induced velocity `v = √(T/(2ρA))` satisfies `T = 2ρA v²`. -/
theorem hover_induced (T rho A : ℝ) (hT : 0 ≤ T) (hr : 0 < rho) (hA : 0 < A) :
    2 * rho * A * Real.sqrt (T / (2 * rho * A)) ^ 2 = T := by
  rw [Real.sq_sqrt (by positivity)]
  field_simp

end WikiPhysics.BladeElementTheory
