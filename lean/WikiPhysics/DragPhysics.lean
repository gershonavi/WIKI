import WikiPhysics.Basic

/-!
# Drag (גרר (פיזיקה))

* **No experimental axiom.** The article's numbers are illustrations with typical parameters
  (a skydiver, a car, a fog droplet), not measurements, so there is no `*_within_error_bar`
  theorem. The Boltzmann constant is the exact SI value from `WikiPhysics.Basic`.
* **Calculus.** `terminal_velocity_ode`: `v(t) = v_t tanh(g t/v_t)` (written as
  `v_t sinh/cosh`) satisfies `v' = g (1 − v²/v_t²)`, i.e. `m v' = m g − k v²` with
  `v_t² = m g/k`. `terminal_speed_fixed_point`: `v = v_t` makes the right-hand side vanish.
* **Algebra.** `drag_power_scaling`: `(½ ρ C A (λ v)²)(λ v) = λ³ (½ ρ C A v²) v`;
  `stokes_settling`: setting `6π μ r v = (4/3)π r³ Δρ g` gives `v = 2 r² Δρ g/(9 μ)`.
* **Numbers.** Bacterium drag `6π · 10⁻³ · 0.5 · 10⁻⁶ · 10⁻⁵ ∈ (0.0942, 0.0943)` pN;
  fog droplet `2 (10⁻⁵)² · 1000 · 9.81/(9 · 1.81 · 10⁻⁵) ∈ (0.0120, 0.0121)` m/s with
  `Re ∈ (0.0159, 0.0160)`; skydiver `v_t² = 2 · 80 · 9.81/(1.2 · 0.43)` between `55.1²` and
  `55.2²`; car drag power at 100 km/h `∈ (8480, 8495)` W and the factor `1.3³ = 2.197`;
  induced-drag coefficient `0.25/(π · 8 · 0.85) ∈ (0.0117, 0.01171)`; Stokes–Einstein
  `k_B · 293/(6π · 10⁻³ · 0.5 · 10⁻⁶) ∈ (4.29, 4.30) × 10⁻¹³ m²/s`.
* **Not checked.** The sphere correlation and the drag-crisis Reynolds number, the time
  10.3 s and the distance 361 m (they need `artanh` and `log cosh`), the Blasius and
  turbulent skin-friction coefficients (they need fractional powers), and the history.
-/

namespace WikiPhysics.DragPhysics
open WikiPhysics Real

noncomputable section

/-! ## Terminal velocity -/

theorem terminal_velocity_ode (g vt t : ℝ) (hv : vt ≠ 0) :
    HasDerivAt (fun t => vt * (sinh (g / vt * t) / cosh (g / vt * t)))
      (g * (1 - (vt * (sinh (g / vt * t) / cosh (g / vt * t))) ^ 2 / vt ^ 2)) t := by
  have hc : cosh (g / vt * t) ≠ 0 := (cosh_pos _).ne'
  have h1 : HasDerivAt (fun t => g / vt * t) (g / vt) t := by
    simpa using (hasDerivAt_id t).const_mul (g / vt)
  have hs := (Real.hasDerivAt_sinh (g / vt * t)).comp t h1
  have hch := (Real.hasDerivAt_cosh (g / vt * t)).comp t h1
  have hq := (hs.div hch hc).const_mul vt
  convert hq using 1
  all_goals (try simp only [Function.comp])
  all_goals first | rfl | (field_simp; ring) | field_simp | ring

theorem terminal_speed_fixed_point (g vt : ℝ) (hv : vt ≠ 0) : g * (1 - vt ^ 2 / vt ^ 2) = 0 := by
  first | (field_simp; ring) | field_simp | simp

/-! ## Scaling laws -/

theorem drag_power_scaling (ρ C A v l : ℝ) :
    (1 / 2 * ρ * C * A * (l * v) ^ 2) * (l * v) = l ^ 3 * ((1 / 2 * ρ * C * A * v ^ 2) * v) := by ring

theorem stokes_settling (μ r v Δρ g : ℝ) (hμ : μ ≠ 0) (hr : r ≠ 0)
    (h : 6 * π * μ * r * v = 4 / 3 * π * r ^ 3 * Δρ * g) : v = 2 * r ^ 2 * Δρ * g / (9 * μ) := by
  have hπ : π ≠ 0 := pi_ne_zero
  rw [eq_div_iff (mul_ne_zero (by norm_num) hμ)]
  have h' : π * r * (6 * μ * v) = π * r * (4 / 3 * r ^ 2 * Δρ * g) := by linear_combination h
  have hpr : π * r ≠ 0 := mul_ne_zero hπ hr
  have h2 := mul_left_cancel₀ hpr h'
  linear_combination (3 / 2 : ℝ) * h2

/-! ## Worked numbers -/

theorem bacterium_drag :
    (0.0942e-12 : ℝ) < 6 * π * 1e-3 * 0.5e-6 * 10e-6 ∧ 6 * π * 1e-3 * 0.5e-6 * 10e-6 < (0.0943e-12 : ℝ) := by
  have h1 := pi_gt_d4; have h2 := pi_lt_d4
  constructor <;> nlinarith

theorem fog_droplet :
    (0.0120 : ℝ) < 2 * (1e-5) ^ 2 * 1000 * 9.81 / (9 * 1.81e-5) ∧
    (2 : ℝ) * (1e-5) ^ 2 * 1000 * 9.81 / (9 * 1.81e-5) < 0.0121 := by
  constructor <;> norm_num

theorem fog_reynolds :
    (0.0159 : ℝ) < 1.2 * 0.01205 * 2e-5 / 1.81e-5 ∧ (1.2 : ℝ) * 0.01205 * 2e-5 / 1.81e-5 < 0.0160 := by
  constructor <;> norm_num

theorem skydiver :
    (55.1 : ℝ) ^ 2 < 2 * 80 * 9.81 / (1.2 * 0.43) ∧ (2 : ℝ) * 80 * 9.81 / (1.2 * 0.43) < 55.2 ^ 2 := by
  constructor <;> norm_num

theorem car_power :
    (8480 : ℝ) < 1 / 2 * 1.2 * 0.30 * 2.2 * (100 / 3.6) ^ 3 ∧
    (1 / 2 : ℝ) * 1.2 * 0.30 * 2.2 * (100 / 3.6) ^ 3 < 8495 := by
  constructor <;> norm_num

theorem speed_factor : (1.3 : ℝ) ^ 3 = 2.197 := by norm_num

theorem induced_drag :
    (0.0117 : ℝ) < 0.25 / (π * 8 * 0.85) ∧ 0.25 / (π * 8 * 0.85) < (0.01171 : ℝ) := by
  have h1 := pi_gt_d4; have h2 := pi_lt_d4
  have hp : (0 : ℝ) < π * 8 * 0.85 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem stokes_einstein :
    (4.29e-13 : ℝ) < kB * 293 / (6 * π * 1e-3 * 0.5e-6) ∧ kB * 293 / (6 * π * 1e-3 * 0.5e-6) < 4.30e-13 := by
  have h1 := pi_gt_d4; have h2 := pi_lt_d4
  have hk : kB = 1.380649e-23 := rfl
  have hp : (0 : ℝ) < 6 * π * 1e-3 * 0.5e-6 := by positivity
  rw [hk]
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

end

end WikiPhysics.DragPhysics
