import WikiPhysics.Basic

/-!
# Buckley–Leverett equation (משוואת באקלי–לברט)

**No experimental axiom.** The article works out the exact solution for Corey relative
permeabilities `k_rw = S²`, `k_ro = (1−S)²` and a viscosity ratio `M = μ_o/μ_w`, which is a
model, not a measurement. Exact checks:
* fractional flow from Darcy's law: `u_w = u_t λ_w/(λ_w + λ_o)`;
* the derivative of `f(S) = M S²/(M S² + (1−S)²)` is `2 M S (1−S)/(M S² + (1−S)²)²`;
* Welge tangent: if `(1+M) S² = 1` (i.e. `S_f = 1/√(1+M)`) then `M S_f² + (1−S_f)² = 2(1−S_f)`
  and the chord slope `f(S_f)/S_f` equals the tangent slope `f'(S_f)`;
* for `M = 1`: `S_f = √2/2`, front speed `f(S_f)/S_f = (1+√2)/2` and breakthrough after
  `2(√2 − 1) ≈ 0.828` pore volumes; the front speed lies between 1.207 and 1.208.
-/

namespace WikiPhysics.BuckleyLeverett

open Real

/-- Darcy: equal pressure gradient in both phases (no capillary pressure, no gravity). -/
theorem fractional_flow (k g lw lo : ℝ) (h : lw + lo ≠ 0) :
    -(k * lw * g) = (-(k * lw * g) + -(k * lo * g)) * (lw / (lw + lo)) := by
  field_simp; ring

noncomputable def D (M S : ℝ) : ℝ := M * S ^ 2 + (1 - S) ^ 2
noncomputable def f (M S : ℝ) : ℝ := M * S ^ 2 / D M S

theorem D_pos (M S : ℝ) (hM : 0 < M) (hS : 0 < S) : 0 < D M S := by
  unfold D; positivity

theorem f_deriv (M S : ℝ) (hM : 0 < M) (hS : 0 < S) :
    HasDerivAt (fun s => M * s ^ 2 / D M s) (2 * M * S * (1 - S) / (D M S) ^ 2) S := by
  have hn : HasDerivAt (fun s => M * s ^ 2) (M * (2 * S)) S := by
    simpa using (hasDerivAt_pow 2 S).const_mul M
  have hd : HasDerivAt (fun s => D M s) (M * (2 * S) - 2 * (1 - S)) S := by
    unfold D
    have h1 : HasDerivAt (fun s => M * s ^ 2) (M * (2 * S)) S := hn
    have h2 : HasDerivAt (fun s => (1 - s) ^ 2) (2 * (1 - S) * (-1)) S := by
      have := ((hasDerivAt_id S).const_sub 1).pow 2
      simpa using this
    convert h1.add h2 using 1; ring
  have hq := hn.div hd (D_pos M S hM hS).ne'
  convert hq using 1
  unfold D; ring

/-- Welge tangency at `S_f = 1/√(1+M)`. -/
theorem welge (M S : ℝ) (hM : 0 < M) (hS : 0 < S) (hS1 : S < 1) (hf : (1 + M) * S ^ 2 = 1) :
    D M S = 2 * (1 - S) ∧ f M S / S = 2 * M * S * (1 - S) / (D M S) ^ 2 := by
  have hD : D M S = 2 * (1 - S) := by unfold D; nlinarith
  refine ⟨hD, ?_⟩
  unfold f
  rw [hD]
  have h1 : (1 - S) ≠ 0 := by linarith
  field_simp
  ring

theorem sqrt2_half_sq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- `M = 1`: front speed `(1+√2)/2`. -/
theorem front_speed_M1 : f 1 (Real.sqrt 2 / 2) / (Real.sqrt 2 / 2) = (1 + Real.sqrt 2) / 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : 0 < Real.sqrt 2 := by positivity
  have hlt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hD : D 1 (Real.sqrt 2 / 2) = 2 - Real.sqrt 2 := by unfold D; nlinarith
  unfold f; rw [hD]
  have hne : (2 - Real.sqrt 2) ≠ 0 := by linarith
  field_simp
  nlinarith

/-- Breakthrough after `1 / front speed = 2(√2 − 1)` pore volumes. -/
theorem breakthrough_M1 : 1 / ((1 + Real.sqrt 2) / 2) = 2 * (Real.sqrt 2 - 1) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : 0 < Real.sqrt 2 := by positivity
  rw [div_eq_iff (by positivity)]
  nlinarith

theorem front_speed_value : (1.207:ℝ) < (1 + Real.sqrt 2) / 2 ∧ (1 + Real.sqrt 2) / 2 < 1.208 := by
  have h1 : (1.414:ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 2 < (1.4143:ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

end WikiPhysics.BuckleyLeverett
