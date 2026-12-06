import WikiPhysics.Basic

/-!
# Slosh dynamics — worked numbers

* first sloshing mode of a rectangular tank, ω₁² = g k tanh(k h), k = π/w;
  the tank of Bäuerlein & Avila (w = 0.5 m, h = 0.4 m) against their measured ω₁;
* truck tank (L = 10 m, h = 1 m): period ≈ 6.5 s;
* equivalent pendulum length ℓ = g/ω²;
* free-surface effect: virtual rise of G = ρ_l i / Δ, and its 1/n² reduction by bulkheads;
* Bond number of a hydrazine tank in microgravity.
-/

namespace WikiPhysics.SloshDynamics

open Real

/-- tanh written through the exponential: tanh x = (e^{2x} − 1)/(e^{2x} + 1). -/
noncomputable def th (x : ℝ) : ℝ := (exp (2 * x) - 1) / (exp (2 * x) + 1)

/-- Potential-theory first-mode frequency squared for w = 0.5 m, h = 0.4 m, g = 9.81 m/s²:
ω₁² = g (π/w) tanh(π h / w). -/
noncomputable def omega1sq : ℝ := 9.81 * (π / 0.5) * th (π * 0.8)

/-- e^{1.6π} > 148, using π > 3.14 and e > 2.7182818283. -/
theorem exp_bound : (148 : ℝ) < exp (2 * (π * 0.8)) := by
  have hpi := Real.pi_gt_d2
  have he := Real.exp_one_gt_d9
  have h5 : exp 5 = exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
  have hp : (2.7182818283 : ℝ) ^ 5 ≤ exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) he.le 5
  have hc : (148 : ℝ) < 2.7182818283 ^ 5 := by norm_num
  have h55 : exp 5 < exp (2 * (π * 0.8)) := Real.exp_lt_exp.mpr (by nlinarith)
  linarith

/-- 147/149 < tanh(0.8π) < 1. -/
theorem th_bounds : (147 / 149 : ℝ) < th (π * 0.8) ∧ th (π * 0.8) < 1 := by
  have hE := exp_bound
  unfold th
  have hpos : (0 : ℝ) < exp (2 * (π * 0.8)) + 1 := by linarith
  constructor
  · rw [lt_div_iff₀ hpos]; linarith
  · rw [div_lt_one hpos]; linarith

/-- ω₁² ∈ (60.7, 61.9) s⁻². -/
theorem omega1sq_bounds : (60.7 : ℝ) < omega1sq ∧ omega1sq < 61.9 := by
  have hpi1 := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  obtain ⟨t1, t2⟩ := th_bounds
  unfold omega1sq
  have key : 9.81 * (π / 0.5) * th (π * 0.8) = 19.62 * (π * th (π * 0.8)) := by ring
  rw [key]
  have tpos : (0 : ℝ) < th (π * 0.8) := by linarith
  have lo := mul_pos (sub_pos.mpr hpi1) (sub_pos.mpr t1)
  have hi := mul_pos (sub_pos.mpr hpi2) tpos
  constructor <;> nlinarith

/-- Bäuerlein & Avila, J. Fluid Mech. 2021 (free decay, w = 0.5 m, h = 0.4 m):
ω₁ = 7.86 ± 0.10 s⁻¹. -/
axiom omega1_exp : ℝ
axiom omega1_measured : (pm 7.86 0.10).mem omega1_exp

theorem omega1_within_error_bar : (pm 7.86 0.10).mem (Real.sqrt omega1sq) := by
  obtain ⟨h1, h2⟩ := omega1sq_bounds
  constructor
  · change (7.86 : ℝ) - 0.10 ≤ _
    exact ((Real.lt_sqrt (by norm_num)).mpr (by nlinarith)).le
  · change _ ≤ (7.86 : ℝ) + 0.10
    exact ((Real.sqrt_lt' (by norm_num)).mpr (by nlinarith)).le

/-- The shallow-water formula ω = k√(gh) = (π/0.5)√(9.81·0.4) would give ω² = (2π)²·3.924 > 154,
i.e. ω > 12.4 s⁻¹: excluded. -/
theorem shallow_water_excluded : ¬ (pm 7.86 0.10).mem (Real.sqrt ((2 * π) ^ 2 * 3.924)) := by
  have hpi := Real.pi_gt_d2
  have hgt : (12.4 : ℝ) < Real.sqrt ((2 * π) ^ 2 * 3.924) :=
    (Real.lt_sqrt (by norm_num)).mpr (by nlinarith)
  rintro ⟨_, h2⟩
  change _ ≤ (7.86 : ℝ) + 0.10 at h2
  linarith

/-- Truck tank, L = 10 m, h = 1 m: k = π/10, kh = 0.314, tanh(0.314) ≈ 0.304:
ω² = 9.81 × 0.31416 × 0.304 ∈ (0.93, 0.94). -/
theorem truck_omega_sq : (0.93 : ℝ) < 9.81 * 0.31416 * 0.304 ∧ (9.81 : ℝ) * 0.31416 * 0.304 < 0.94 := by
  constructor <;> norm_num

/-- … so the period 2π/ω with ω ∈ (0.964, 0.970) lies in (6.4, 6.6) s. -/
theorem truck_period (w : ℝ) (h1 : 0.964 < w) (h2 : w < 0.970) :
    (6.4 : ℝ) < 2 * π / w ∧ 2 * π / w < 6.6 := by
  have hpi1 := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  have hw : 0 < w := by linarith
  constructor
  · rw [lt_div_iff₀ hw]; nlinarith
  · rw [div_lt_iff₀ hw]; nlinarith

/-- Equivalent pendulum of the lab tank: ℓ = g/ω² = 9.81/60.8 ∈ (0.161, 0.162) m. -/
theorem pendulum_length : (0.161 : ℝ) < 9.81 / 60.8 ∧ (9.81 : ℝ) / 60.8 < 0.162 := by
  constructor <;> norm_num

/-- Free surface: oil (900 kg/m³), tank 10 m × 8 m, ship 5000 t: i = 10·8³/12,
rise of G = ρ i / Δ ∈ (7.6, 7.7) cm. -/
theorem free_surface_rise : (0.076 : ℝ) < 900 * (10 * 8 ^ 3 / 12) / 5e6 ∧
    (900 : ℝ) * (10 * 8 ^ 3 / 12) / 5e6 < 0.077 := by
  constructor <;> norm_num

/-- A longitudinal bulkhead (two tanks of width b/2) divides the free-surface moment by 4. -/
theorem bulkhead_quarter (l b : ℝ) : 2 * (l * (b / 2) ^ 3 / 12) = (l * b ^ 3 / 12) / 4 := by ring

/-- Bond number ρ g_eff R²/σ for hydrazine (1010 kg/m³, σ = 0.066 N/m) in a 0.5 m-radius tank at
10⁻⁶ g: ∈ (0.037, 0.038) — surface tension dominates. -/
theorem bond_microgravity : (0.037 : ℝ) < 1010 * 9.81e-6 * 0.5 ^ 2 / 0.066 ∧
    (1010 : ℝ) * 9.81e-6 * 0.5 ^ 2 / 0.066 < 0.038 := by
  constructor <;> norm_num

end WikiPhysics.SloshDynamics
