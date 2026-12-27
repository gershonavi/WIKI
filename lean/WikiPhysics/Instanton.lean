import WikiPhysics.Basic

/-!
# Instanton (אינסטנטון)

Checks of the worked examples of the article.

* **Bogomolny bound** (algebraic core): `½ s² + ½ w² = ½ (s − w)² + s w`, so the Euclidean
  Lagrangian `½ m ẋ² + V` is at least `√(2mV) ẋ`, with equality on the first-order equation.
* **Double-well instanton**: for `V = λ (x² − a²)²`, the kink `x = a tanh(ωτ/2)` solves
  `√m ẋ = √(2V)` when `ω = 2a√(2λ/m)` (algebraic check with `t = tanh`, `ẋ = (aω/2)(1 − t²)`),
  and then `ω² = 8λa²/m = V''(a)/m`.
* **Instanton action**: `∫_{−a}^{a} (a² − x²) dx = 4a³/3`, so `S₀ = (4/3)√(2mλ) a³`;
  with `m = 1` this equals `ω³/(12λ)`.
* **Tunnel splitting** in the example `S₀/ħ = 10`: the leading instanton formula
  `ΔE/ħω = 2√(6S₀/π) e^{−S₀}` lies between `3.96 × 10⁻⁴` and `3.98 × 10⁻⁴`.
  (The comparison with a numerical diagonalization, `3.546 × 10⁻⁴`, is our own Python computation
  and is not checked here.)
* **Exclusion theorem for the QCD θ angle**: experimental axiom `|d_n| ≤ 1.8 × 10⁻²⁶ e·cm`
  (nEDM collaboration 2020, 90 % C.L. upper limit, as we recall it); theory `d_n = κ θ` with
  `κ` anywhere in `[1, 3] × 10⁻¹⁶ e·cm` (our rough range of the model-dependent estimates).
  We prove that `θ = 10⁻⁹` is excluded for every such `κ` (`theta_outside_error_bar`).
-/

namespace WikiPhysics.Instanton

open WikiPhysics Real

theorem bogomolny (s w : ℝ) : (1 / 2) * s ^ 2 + (1 / 2) * w ^ 2 = (1 / 2) * (s - w) ^ 2 + s * w := by
  ring

theorem bogomolny_bound (s w : ℝ) : s * w ≤ (1 / 2) * s ^ 2 + (1 / 2) * w ^ 2 := by
  nlinarith [sq_nonneg (s - w)]

/-- `ẋ = (aω/2)(1 − t²)` equals `√(2λ/m) (a² − x²)` with `x = a t`, when `ω = 2 a k`,
`k = √(2λ/m)`. -/
theorem kink_first_order (a k t : ℝ) :
    a * (2 * a * k) / 2 * (1 - t ^ 2) = k * (a ^ 2 - (a * t) ^ 2) := by ring

/-- `ω² = 8 λ a²/m` from `ω = 2a√(2λ/m)` -/
theorem omega_sq (a l m : ℝ) (hl : 0 ≤ l) (hm : 0 < m) :
    (2 * a * Real.sqrt (2 * l / m)) ^ 2 = 8 * l * a ^ 2 / m := by
  have h : Real.sqrt (2 * l / m) ^ 2 = 2 * l / m := Real.sq_sqrt (by positivity)
  calc (2 * a * Real.sqrt (2 * l / m)) ^ 2 = 4 * a ^ 2 * Real.sqrt (2 * l / m) ^ 2 := by ring
    _ = 8 * l * a ^ 2 / m := by rw [h]; ring

theorem action_integral (a : ℝ) : ∫ x in (-a)..a, (a ^ 2 - x ^ 2) = 4 * a ^ 3 / 3 := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((continuous_pow 2).intervalIntegrable (-a) a)]
  rw [intervalIntegral.integral_const, integral_pow, smul_eq_mul]
  ring

/-- With `m = 1`: `S₀ = (4/3)√(2λ) a³` and `ω = 2a√(2λ)` give `S₀ = ω³/(12 λ)`, written
with `k = √(2λ)`, `k² = 2λ`. -/
theorem action_omega (a k : ℝ) (hk : k ≠ 0) :
    4 / 3 * k * a ^ 3 = (2 * a * k) ^ 3 / (12 * (k ^ 2 / 2)) := by
  field_simp; ring

/-! ## Tunnel splitting at `S₀ = 10` -/

theorem sqrt_bounds : 4.37 < Real.sqrt (60 / π) ∧ Real.sqrt (60 / π) < 4.371 := by
  have p1 := pi_gt_d4; have p2 := pi_lt_d4
  have hpos : 0 < π := pi_pos
  constructor
  · have h1 : (4.37 : ℝ) ^ 2 < 60 / π := by rw [lt_div_iff₀ hpos]; nlinarith
    calc (4.37 : ℝ) = Real.sqrt (4.37 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt (60 / π) := Real.sqrt_lt_sqrt (by norm_num) h1
  · have h1 : 60 / π < (4.371 : ℝ) ^ 2 := by rw [div_lt_iff₀ hpos]; nlinarith
    calc Real.sqrt (60 / π) < Real.sqrt (4.371 ^ 2) := Real.sqrt_lt_sqrt (by positivity) h1
      _ = 4.371 := Real.sqrt_sq (by norm_num)

theorem exp10_bounds : 22026 < Real.exp 10 ∧ Real.exp 10 < 22027 := by
  have e0 := Real.exp_one_gt_d9
  have e1 := Real.exp_one_lt_d9
  have h10 : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h10]
  constructor
  · have : (2.7182818283 : ℝ) ^ 10 < Real.exp 1 ^ 10 :=
      pow_lt_pow_left₀ e0 (by norm_num) (by norm_num)
    have : (22026 : ℝ) < 2.7182818283 ^ 10 := by norm_num
    linarith
  · have : Real.exp 1 ^ 10 < (2.7182818286 : ℝ) ^ 10 :=
      pow_lt_pow_left₀ e1 (by positivity) (by norm_num)
    have : (2.7182818286 : ℝ) ^ 10 < 22027 := by norm_num
    linarith

/-- `2 √(6 S₀/π) e^{−S₀}` at `S₀ = 10` -/
noncomputable def splitting10 : ℝ := 2 * Real.sqrt (6 * 10 / π) / Real.exp 10

theorem splitting10_bounds : 3.96e-4 < splitting10 ∧ splitting10 < 3.98e-4 := by
  obtain ⟨s1, s2⟩ := sqrt_bounds
  obtain ⟨x1, x2⟩ := exp10_bounds
  have h60 : (6 * 10 : ℝ) = 60 := by norm_num
  unfold splitting10; rw [h60]
  have hpos : 0 < Real.exp 10 := Real.exp_pos 10
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

/-! ## The θ angle and the neutron electric dipole moment -/

axiom dn : ℝ
/-- `|d_n| ≤ 1.8 × 10⁻²⁶ e·cm` (nEDM 2020, 90 % C.L.). -/
axiom dn_bar : (pm 0 1.8e-26).mem dn

/-- `θ = 10⁻⁹` predicts `|d_n| ≥ 10⁻²⁵ e·cm` for every `κ ∈ [1, 3] × 10⁻¹⁶`: excluded. -/
theorem theta_outside_error_bar (κ : ℝ) (h1 : 1e-16 ≤ κ) (h2 : κ ≤ 3e-16) :
    ¬ (pm 0 1.8e-26).mem (κ * 1e-9) := by
  rintro ⟨_, hb⟩
  have : (1e-16 : ℝ) * 1e-9 ≤ κ * 1e-9 := by nlinarith
  norm_num at hb this
  linarith

/-- the bound on θ implied by the smallest `κ`: `θ ≤ 1.8 × 10⁻¹⁰` -/
theorem theta_bound (θ : ℝ) (h : (pm 0 1.8e-26).mem (1e-16 * θ)) : θ ≤ 1.8e-10 := by
  obtain ⟨_, hb⟩ := h
  norm_num at hb
  linarith

end WikiPhysics.Instanton
