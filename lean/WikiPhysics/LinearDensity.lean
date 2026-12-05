import WikiPhysics.Basic

/-!
# Linear density

Checks for the Hebrew article "צפיפות קווית":

* a rod with `λ(x) = 2 + 4x²` kg/m on [0, 1] m has mass `∫λ = 10/3` kg and centre of mass
  `∫xλ / M = 0.6` m;
* textile units: 1 tex = 10⁻⁶ kg/m, 1 denier = 1/9 tex, 1 dtex = 1/10 tex;
* rails: 60 kg/m is 120.9 lb/yd;
* vibroscope / string: fundamental `f = √(T/μ)/(2L)` ⇒ `μ = T/(4L²f²)`;
* D'Addario PL010 plain steel (unit weight 2.215 × 10⁻⁵ lb/in) at E4 (329.63 Hz) on a 25.5-inch scale:
  `T = μ(2Lf)²` = 16.21 lbf, inside the published 16.2 lbf (rounded to 0.1 lbf).
-/

namespace WikiPhysics.LinearDensity

theorem rod_mass : ∫ x in (0 : ℝ)..1, (2 + 4 * x ^ 2) = 10 / 3 := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x => 2 * x + 4 * x ^ 3 / 3) (2 + 4 * x ^ 2) x := by
    intro x _
    have := ((hasDerivAt_id' x).const_mul 2).add (((hasDerivAt_pow 3 x).const_mul 4).div_const 3)
    refine this.congr_deriv ?_
    push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by apply Continuous.intervalIntegrable; fun_prop)]
  norm_num

theorem rod_moment : ∫ x in (0 : ℝ)..1, x * (2 + 4 * x ^ 2) = 2 := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x => x ^ 2 + x ^ 4) (x * (2 + 4 * x ^ 2)) x := by
    intro x _
    have := (hasDerivAt_pow 2 x).add (hasDerivAt_pow 4 x)
    refine this.congr_deriv ?_
    push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by apply Continuous.intervalIntegrable; fun_prop)]
  norm_num

theorem centre_of_mass : (2 : ℝ) / (10 / 3) = 0.6 := by norm_num

theorem denier_tex : (1 : ℝ) / 9000 * 1000 = 1 / 9 := by norm_num

theorem rail_60 : 120.9 < (60 : ℝ) * 0.9144 / 0.45359237 ∧ (60 : ℝ) * 0.9144 / 0.45359237 < 121.0 := by
  constructor <;> norm_num

theorem vibroscope (T μ L f : ℝ) (hμ : 0 < μ) (hL : 0 < L) (hf : f = Real.sqrt (T / μ) / (2 * L))
    (hT : 0 ≤ T) : μ = T / (4 * L ^ 2 * f ^ 2) ∨ T = 0 := by
  rcases eq_or_lt_of_le hT with h0 | hpos
  · exact Or.inr h0.symm
  left
  have hs : Real.sqrt (T / μ) ^ 2 = T / μ := Real.sq_sqrt (by positivity)
  subst hf
  have hT0 : T ≠ 0 := hpos.ne'
  rw [div_pow, mul_pow, hs]
  field_simp
  norm_num

/-- Tension of the PL010 string at E4, in pound-force. -/
noncomputable def tensionLbf : ℝ :=
  (2.215e-5 * 0.45359237 / 0.0254) * (2 * (25.5 * 0.0254) * 329.63) ^ 2 / 4.4482216152605

axiom tensionChart : ℝ
axiom tensionChart_bar : (pm 16.2 0.05).mem tensionChart

theorem string_within_error_bar : (pm 16.2 0.05).mem tensionLbf := by
  simp only [pm, Bar.mem, tensionLbf]; constructor <;> norm_num

end WikiPhysics.LinearDensity
