import WikiPhysics.Basic

/-!
# Baroclinity (בארוקליניות)

* The curl of `−∇p/ρ` in a plane, from the quotient rule and equal mixed partials:
  `(ρ_x p_y − ρ_y p_x)/ρ²`; it vanishes when `ρ = ρ(p)`.
* Salt tank, Bjerknes circulation for a sea breeze, relaxation to `aτ` under linear friction.
* Angle between isobaric and isopycnic surfaces for 30 K over 3000 km; thermal wind.
* Energy released by a lock exchange, `U = ½√(g'H)`; Eady growth rate for the same shear.

**No experimental axiom**: the temperatures and lengths are round illustrative values, and no measured
quantity is being predicted. The Eady coefficient 0.31 is taken as given (it is discussed in the module
on baroclinic instability). The vorticity equation is checked only in its two-dimensional source term.
-/

namespace WikiPhysics.Baroclinity

open Real

noncomputable section

/-- `∂x(−p_y/ρ) − ∂y(−p_x/ρ)`, each derivative written out by the quotient rule, `pxy` common -/
theorem source_term (ρ ρx ρy px py pxy : ℝ) (h : ρ ≠ 0) :
    -((pxy * ρ - py * ρx) / ρ ^ 2) + (pxy * ρ - px * ρy) / ρ ^ 2 = (ρx * py - ρy * px) / ρ ^ 2 := by
  field_simp; ring

/-- the quotient rule used above -/
theorem quotient_rule (p r : ℝ → ℝ) (x p' r' : ℝ) (hp : HasDerivAt p p' x) (hr : HasDerivAt r r' x)
    (h : r x ≠ 0) : HasDerivAt (fun t => p t / r t) ((p' * r x - p x * r') / r x ^ 2) x := hp.div hr h

theorem barotropic (ρ k px py : ℝ) : ((k * px) * py - (k * py) * px) / ρ ^ 2 = 0 := by
  have : (k * px) * py - (k * py) * px = 0 := by ring
  rw [this, zero_div]

theorem salt_tank : (9.81 : ℝ) * 10 / 1000 = 0.0981 := by norm_num

/-! ## Sea breeze; `ln(1000/900)` is bounded by its first terms -/

theorem log_ratio : 0.1052 < Real.log (1000 / 900) ∧ Real.log (1000 / 900) < 0.1056 := by
  have e1 : (1000 / 900 : ℝ) = 10 / 9 := by norm_num
  rw [e1]
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have h := Real.exp_bound' (x := 0.1052) (by norm_num) (by norm_num) (n := 4) (by norm_num)
    refine lt_of_le_of_lt h ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h := Real.sum_le_exp_of_nonneg (x := 0.1056) (by norm_num) 4
    refine lt_of_lt_of_le ?_ h
    norm_num [Finset.sum_range_succ, Nat.factorial]

def circ : ℝ := 287 * Real.log (1000 / 900) * 5
theorem circ_value : 150.9 < circ ∧ circ < 151.6 := by
  have h := log_ratio
  unfold circ
  constructor <;> linarith [h.1, h.2]
theorem breeze_one_hour : 8.7 < circ / 61800 * 3600 ∧ circ / 61800 * 3600 < 8.9 := by
  have h := circ_value
  constructor <;> linarith [h.1, h.2]
theorem breeze_terminal : 5.8 < circ / 61800 * 2400 ∧ circ / 61800 * 2400 < 5.95 := by
  have h := circ_value
  constructor <;> linarith [h.1, h.2]
/-- `u = aτ(1−e^{−t/τ})` solves `u' = a − u/τ` -/
theorem friction_solution (a τ t : ℝ) (hτ : τ ≠ 0) :
    HasDerivAt (fun s => a * τ * (1 - Real.exp (-s / τ))) (a - (a * τ * (1 - Real.exp (-t / τ))) / τ) t := by
  have h1 : HasDerivAt (fun s : ℝ => -s / τ) (-1 / τ) t := ((hasDerivAt_id t).neg).div_const τ
  have h2 := ((h1.exp).const_sub 1).const_mul (a * τ)
  convert h2 using 1
  field_simp
  ring

/-! ## Atmosphere -/

def ry : ℝ := 1e-5 / 260
def rz : ℝ := 9.81 / (287 * 260) - 0.0065 / 260
theorem slope : |ry / rz - 3.61e-4| < 0.01e-4 := by unfold ry rz; rw [abs_lt]; constructor <;> norm_num
/-- in degrees: about 0.0207 -/
theorem angle_degrees : 0.0205 < ry / rz * 180 / π ∧ ry / rz * 180 / π < 0.0209 := by
  have h1 := Real.pi_gt_d4; have h2 := Real.pi_lt_d4
  norm_num at h1 h2
  have hp := Real.pi_pos
  unfold ry rz
  constructor
  · rw [lt_div_iff₀ hp]; norm_num; linarith
  · rw [div_lt_iff₀ hp]; norm_num; linarith
theorem without_rotation : |9.81 * ry * 86400 - 0.0326| < 0.0001 := by
  unfold ry; rw [abs_lt]; constructor <;> norm_num
def shear : ℝ := 9.81 * ry / 1e-4
theorem thermal_wind : |shear * 10000 - 37.7| < 0.1 := by unfold shear ry; rw [abs_lt]; constructor <;> norm_num
theorem eady_growth : |0.31 * (1e-4 / 0.01) * shear - 1.17e-5| < 0.01e-5 := by
  unfold shear ry; rw [abs_lt]; constructor <;> norm_num
/-- doubling time 16.4 h: `ln 2 / σ` -/
theorem eady_doubling : 16.3 * 3600 * 1.17e-5 < Real.log 2 ∧ Real.log 2 < 16.6 * 3600 * 1.17e-5 := by
  have h1 := Real.log_two_gt_d9; have h2 := Real.log_two_lt_d9
  norm_num at h1 h2
  constructor <;> norm_num <;> linarith

/-! ## Lock exchange -/

theorem released (g H r1 r2 : ℝ) :
    (r1 + r2) / 2 * (g * H ^ 2 / 2) - (r2 * g * (H / 2) * (H / 4) + r1 * g * (H / 2) * (3 * H / 4))
      = g * H ^ 2 * (r2 - r1) / 8 := by ring
theorem front_speed (ρ U H g dρ : ℝ) (hρ : ρ ≠ 0) (hH : H ≠ 0)
    (h : 1 / 2 * ρ * U ^ 2 * H = 1 / 8 * g * H ^ 2 * dρ) : U ^ 2 = g * dρ / ρ * H / 4 := by
  have h2 : H * (ρ * U ^ 2) = H * (g * dρ * H / 4) := by linarith
  have h3 := mul_left_cancel₀ hH h2
  field_simp
  linarith
theorem lock_number : |(0.070 : ℝ) ^ 2 - 0.0981 * 0.2 / 4| < 0.00001 := by
  rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.Baroclinity
