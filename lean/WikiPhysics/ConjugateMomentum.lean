import WikiPhysics.Basic

/-!
# Conjugate momentum (תנע צמוד)

Exact statements:
* `radial`, `angular`: `∂L/∂ṙ = m ṙ` and `∂L/∂θ̇ = m r² θ̇` for a particle in a plane;
* `circuit`: for an LC circuit the momentum conjugate to the charge is the flux `ℓ Q̇`;
* `rotating`: on a merry-go-round `∂L/∂v = m (v + Ω r)`;
* `area`: free fall maps the (q, p) plane with determinant 1;
* `london`: zero canonical momentum in a rotating superconductor gives `B = -2 m Ω / q`.

Experiment (axiom with the published bar, Tate, Felch, Cabrera, PRB 42, 7885, 1990):
* `ratio`: Cooper pair mass / (2 m_e) = 1.000084 ± 0.000021.
* `pair_mass_near_two`: the ratio is within 1.1e-4 of 1 (this supports the principle);
* `theory_outside_error_bar`: the published prediction 0.999992 is below the bar: the discrepancy is unexplained.
-/

namespace WikiPhysics.ConjugateMomentum

noncomputable section

theorem quad (a b x : ℝ) : HasDerivAt (fun x => a / 2 * x ^ 2 + b) (a * x) x := by
  have h := ((hasDerivAt_pow 2 x).const_mul (a / 2)).add_const b
  convert h using 1
  ring

/-- `L = m/2 ṙ² + (terms without ṙ)` -/
theorem radial (m b v : ℝ) : HasDerivAt (fun v => m / 2 * v ^ 2 + b) (m * v) v := quad m b v

theorem angular (m r b w : ℝ) : HasDerivAt (fun w => m * r ^ 2 / 2 * w ^ 2 + b) (m * r ^ 2 * w) w :=
  quad (m * r ^ 2) b w

theorem circuit (l b i : ℝ) : HasDerivAt (fun i => l / 2 * i ^ 2 + b) (l * i) i := quad l b i

/-- tangential velocity `v` measured on a platform with rim speed `u = Ω r` -/
theorem rotating (m u v : ℝ) : HasDerivAt (fun v => m / 2 * (v + u) ^ 2) (m * (v + u)) v := by
  have h0 : HasDerivAt (fun v : ℝ => v + u) 1 v := (hasDerivAt_id v).add_const u
  have h := (h0.pow 2).const_mul (m / 2)
  convert h using 1
  ring

/-- `q' = q + p t/m - g t²/2`, `p' = p - m g t`: matrix (1, t/m; 0, 1) -/
theorem area (t m : ℝ) : Matrix.det !![1, t / m; 0, 1] = 1 := by
  simp [Matrix.det_fin_two]

theorem london (m q B W r : ℝ) (hq : q ≠ 0) (hr : r ≠ 0) (h : m * (W * r) + q * (B * r / 2) = 0) :
    B = -2 * m * W / q := by
  have h1 : r * (2 * m * W + q * B) = 0 := by linear_combination 2 * h
  have h2 : 2 * m * W + q * B = 0 := by
    rcases mul_eq_zero.mp h1 with h3 | h3
    · exact absurd h3 hr
    · exact h3
  rw [eq_div_iff hq]
  linarith

/-- 100 turns per second: 628 rad/s, field in tesla -/
theorem example_field : (7.1e-9 : ℝ) < 2 * 9.1094e-31 * 628 / 1.60218e-19 ∧
    (2 * 9.1094e-31 * 628 / 1.60218e-19 : ℝ) < (7.2e-9 : ℝ) := by norm_num

/-! ## The mass of a Cooper pair -/

axiom ratio : ℝ
axiom ratio_bar : (pm 1.000084 0.000021).mem ratio

theorem pair_mass_near_two : (1 : ℝ) < ratio ∧ ratio < (1.00011 : ℝ) := by
  have h1 : (1.000084 - 0.000021 : ℝ) ≤ ratio := ratio_bar.1
  have h2 : ratio ≤ (1.000084 + 0.000021 : ℝ) := ratio_bar.2
  norm_num at h1 h2
  constructor <;> linarith

theorem theory_outside_error_bar : (0.999992 : ℝ) < ratio := by
  linarith [pair_mass_near_two.1]

/-- the gap, 92 parts per million, is more than four standard errors -/
theorem gap : (4 * 0.000021 : ℝ) < 1.000084 - 0.999992 := by norm_num

end

end WikiPhysics.ConjugateMomentum
