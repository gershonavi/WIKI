import WikiPhysics.Basic

/-!
# Lagrangian mechanics (מכניקה לגרנז'יאנית)

* **Measured input.** The only measured quantity used is the electron mass `m_e`, the CODATA
  axiom of `WikiPhysics.Basic` with its published bar. From it `cyclotron_within_bar` proves
  that the cyclotron angular frequency `eB/m_e` of an electron in `B = 1 T`, derived in the
  article from the Lagrangian `L = m v²/2 − qφ + q v·A`, lies between `1.7588 × 10¹¹` and
  `1.7589 × 10¹¹ rad/s`. There is no independent experimental axiom for the mechanical examples.
* **Exact algebra.**
  - `total_derivative_gauge`: adding `df/dt` to `L` changes `∂L/∂q̇` by `∂f/∂q` and `∂L/∂q`
    by `d/dt(∂f/∂q)`, so the Euler–Lagrange expression is unchanged.
  - `cart_reduction`: eliminating the cart, `ℓ(1 − m/(M + m)) = ℓM/(M + m)`.
  - `hoop_linearisation`: at `cos θ* = g/(RΩ²)` the slope of `sin θ (Ω² cos θ − g/R)` is
    `−Ω² sin² θ*`.
  - `lorentz_x`: in the symmetric gauge the Euler–Lagrange equation for `x` is `mẍ = qBẏ`.
  - `tension_bottom`: `T = m(g + v²/ℓ)` with `v² = 2gℓ` gives `3mg`.
* **Numbers.** `3mg = 29.43 N`; the cart–pendulum `ω² = 29.43 s⁻²` and period between `1.157`
  and `1.160 s` (fixed support between `1.418` and `1.419 s`); the hoop critical
  `Ω_c² = 98.1 s⁻²`, `cos θ* ≈ 0.5005` and `ω² ≈ 146.9 s⁻²` at `Ω = 14 rad/s`; the damped
  oscillator's `ζ = 0.1`.
* **Not checked.** Derivations from d'Alembert's principle and Hamilton's principle, Noether's
  theorem and the numerical integration of the figure are not formalised.
-/

namespace WikiPhysics.LagrangianMechanics
open WikiPhysics

noncomputable section

/-- With `L' = L + ḟ`, `ḟ = f_q q̇ + f_t`: the extra terms in `d/dt ∂L'/∂q̇ − ∂L'/∂q` are
`d/dt(f_q) − ∂ḟ/∂q`, and `d/dt(f_q) = f_qq q̇ + f_qt = ∂ḟ/∂q`. -/
theorem total_derivative_gauge (dtLv Lq fqq fqt qd : ℝ) :
    (dtLv + (fqq * qd + fqt)) - (Lq + (fqq * qd + fqt)) = dtLv - Lq := by ring

theorem tension_bottom (m g l : ℝ) (hl : l ≠ 0) : m * (g + 2 * g * l / l) = 3 * m * g := by
  have : 2 * g * l / l = 2 * g := by field_simp
  rw [this]; ring

theorem tension_number : 3 * (1 : ℝ) * 9.81 = 29.43 := by norm_num

theorem cart_reduction (M m l : ℝ) (h : M + m ≠ 0) :
    l * (1 - m / (M + m)) = l * M / (M + m) := by
  field_simp; ring

/-- `ω² = (g/ℓ)(M + m)/M` for `g = 9.81`, `ℓ = 0.5`, `M = 2`, `m = 1`. -/
theorem cart_omega_sq : (9.81 : ℝ) / 0.5 * ((2 + 1) / 2) = 29.43 := by norm_num

theorem cart_period : 1.157 < 2 * Real.pi / Real.sqrt 29.43 ∧ 2 * Real.pi / Real.sqrt 29.43 < 1.160 := by
  have s1 : Real.sqrt ((5.42 : ℝ) ^ 2) < Real.sqrt 29.43 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have s2 : Real.sqrt (29.43 : ℝ) < Real.sqrt ((5.43 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [Real.sqrt_sq (by norm_num)] at s1 s2
  have p1 := Real.pi_gt_d4; have p2 := Real.pi_lt_d4
  have hpos : 0 < Real.sqrt 29.43 := by linarith
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

/-- Fixed support: `2π √(ℓ/g)` with `ℓ/g = 0.5/9.81`, i.e. `2π/√19.62`. -/
theorem fixed_period : 1.418 < 2 * Real.pi / Real.sqrt 19.62 ∧ 2 * Real.pi / Real.sqrt 19.62 < 1.419 := by
  have s1 : Real.sqrt ((4.429 : ℝ) ^ 2) < Real.sqrt 19.62 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have s2 : Real.sqrt (19.62 : ℝ) < Real.sqrt ((4.4295 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [Real.sqrt_sq (by norm_num)] at s1 s2
  have p1 := Real.pi_gt_d4; have p2 := Real.pi_lt_d4
  have hpos : 0 < Real.sqrt 19.62 := by linarith
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

/-- Linearisation about the off-axis equilibrium of the bead on a spinning hoop:
`d/dθ [sin θ (Ω² cos θ − g/R)] = cos θ (Ω² cos θ − g/R) − Ω² sin² θ`, and the first term
vanishes when `Ω² cos θ* = g/R`. -/
theorem hoop_linearisation (Ω c s gR : ℝ) (hc : Ω ^ 2 * c = gR) :
    c * (Ω ^ 2 * c - gR) - Ω ^ 2 * s ^ 2 = -(Ω ^ 2 * s ^ 2) := by
  rw [hc]; ring

theorem hoop_numbers :
    (9.81 : ℝ) / 0.1 = 98.1 ∧
    (0.5005 : ℝ) < 98.1 / 14 ^ 2 ∧ (98.1 : ℝ) / 14 ^ 2 < 0.5006 ∧
    (146.8 : ℝ) < 14 ^ 2 * (1 - (98.1 / 14 ^ 2) ^ 2) ∧ (14 : ℝ) ^ 2 * (1 - (98.1 / 14 ^ 2) ^ 2) < 147 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Symmetric gauge `L = m(ẋ² + ẏ²)/2 + (qB/2)(xẏ − yẋ)`:
`d/dt(mẋ − qBy/2) − qBẏ/2 = mẍ − qBẏ`. -/
theorem lorentz_x (m q B xdd yd : ℝ) :
    (m * xdd - q * B * yd / 2) - q * B * yd / 2 = m * xdd - q * B * yd := by ring

/-- Cyclotron angular frequency of an electron in 1 T, rad/s. -/
def omegaC : ℝ := e * 1 / m_e

theorem cyclotron_within_bar : 1.7588e11 < omegaC ∧ omegaC < 1.7589e11 := by
  have hb := m_e_bar
  have hpos := m_e_pos
  unfold omegaC e
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

/-- Damped oscillator `m = 1 kg`, `k = 100 N/m`, `b = 2 kg/s`: `ζ = b/(2√(km)) = 2/(2·10) = 0.1`. -/
theorem damping_ratio : (2 : ℝ) / (2 * Real.sqrt (100 * 1)) = 0.1 := by
  have : Real.sqrt (100 * 1 : ℝ) = 10 := by
    rw [show (100 * 1 : ℝ) = 10 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  rw [this]; norm_num

end

end WikiPhysics.LagrangianMechanics
