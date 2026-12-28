import WikiPhysics.Basic

/-!
# Shallow water equations (משוואות המים הרדודים)

**Experimental axiom** (per cent): delay of far-field tsunamis against the long-wave speed `√(gH)`. The review (Prog. Earth
Planet. Sci. 10, 2023) gives the range 1–1.5 %; it is encoded as `1.25 ± 0.25`, so the bar is the published range, not a
standard error.
* `long_wave_excluded`: the plain equations (delay 0) are outside;
* `compressibility_excluded`: the compression of sea water alone, `gH/(4c²) = 0.44 %`, is outside too.
No theorem claims agreement: the elastic and gravitational corrections are only quoted.

Derivations: `momentum_forms` (conservative form gives the simple form), `linear_wave`, `riemann` (the characteristic
combinations), `dam_break` and `dam_site` (4/9), `hydraulic_jump`, `jump_loss` (energy loss) and `jump_up`.
Numbers: speeds, dam of 10 m, `Fr = 3`, geostrophic slope, Rossby radius.
In the derivations partial derivatives are treated as symbols.
* `greens_law` (400^{1/4}), `seiche`, `bore_speed` (from the jump relation), `bore_numbers`, `steepening`, `energy_balance` (partial derivatives as symbols), `flood_wave`.
-/

namespace WikiPhysics.ShallowWaterEquations

open WikiPhysics

noncomputable section

axiom delay : ℝ
axiom delay_measured : (pm 1.25 0.25).mem delay

theorem long_wave_excluded : 0 < delay := by
  have h : (1.25 : ℝ) - 0.25 ≤ delay := delay_measured.1
  linarith

theorem compressibility_excluded : 100 * (9.81 * 4000 / (4 * 1500 ^ 2)) < delay := by
  have h : (1.25 : ℝ) - 0.25 ≤ delay := delay_measured.1
  have h2 : 100 * (9.81 * 4000 / (4 * 1500 ^ 2)) < (0.44 : ℝ) := by norm_num
  linarith

/-- `ht, hx, ut, ux, bx` are partial derivatives; `(hu)_t + (hu² + gh²/2)_x = −g h b_x` and mass conservation -/
theorem momentum_forms (h u g ht hx ut ux bx : ℝ) (hh : h ≠ 0) (mass : ht + hx * u + h * ux = 0)
    (mom : ht * u + h * ut + (hx * u ^ 2 + 2 * h * u * ux + g * h * hx) = -(g * h * bx)) :
    ut + u * ux = -(g * (hx + bx)) := by
  have e : h * (ut + u * ux + g * (hx + bx)) = 0 := by linear_combination mom - u * mass
  rcases mul_eq_zero.1 e with h1 | h1
  · exact absurd h1 hh
  · linarith

/-- `ζ_tt = −H u_xt`, `u_xt = −g ζ_xx` -/
theorem linear_wave (H g ztt uxt zxx : ℝ) (h1 : ztt = -(H * uxt)) (h2 : uxt = -(g * zxx)) : ztt = g * H * zxx := by
  rw [h1, h2]; ring

/-- with `c² = g h`: `2 c c_t = g h_t`, `2 c c_x = g h_x` -/
theorem riemann (h u g c ht hx ut ux ct cx : ℝ) (hc : c ≠ 0) (e : c ^ 2 = g * h) (e1 : 2 * c * ct = g * ht)
    (e2 : 2 * c * cx = g * hx) (mass : ht + hx * u + h * ux = 0) (mom : ut + u * ux = -(g * hx)) :
    (ut + 2 * ct) + (u + c) * (ux + 2 * cx) = 0 := by
  have k : c * ((ut + 2 * ct) + (u + c) * (ux + 2 * cx)) = 0 := by
    linear_combination c * mom + g * mass + e1 + u * e2 + ux * e + c * e2
  rcases mul_eq_zero.1 k with h1 | h1
  · exact absurd h1 hc
  · exact h1

/-- `s = x/t` -/
theorem dam_break (c0 c u s : ℝ) (h1 : u + 2 * c = 2 * c0) (h2 : u - c = s) :
    c = (2 * c0 - s) / 3 ∧ u = 2 / 3 * (c0 + s) := by constructor <;> linarith

theorem dam_site (h0 h g c0 : ℝ) (hg : g ≠ 0) (e0 : c0 ^ 2 = g * h0) (e : (2 / 3 * c0) ^ 2 = g * h) : h = 4 / 9 * h0 := by
  have k : g * (h - 4 / 9 * h0) = 0 := by linear_combination (4 / 9) * e0 - e
  rcases mul_eq_zero.1 k with h1 | h1
  · exact absurd h1 hg
  · linarith

theorem hydraulic_jump (h1 h2 u1 u2 g : ℝ) (p1 : 0 < h1) (p2 : 0 < h2) (hne : h2 ≠ h1)
    (mass : h1 * u1 = h2 * u2) (mom : h1 * u1 ^ 2 + g * h1 ^ 2 / 2 = h2 * u2 ^ 2 + g * h2 ^ 2 / 2) :
    g * h2 * (h1 + h2) = 2 * h1 * u1 ^ 2 := by
  have k : (h2 - h1) * (g * h2 * (h1 + h2) - 2 * h1 * u1 ^ 2) = 0 := by
    linear_combination (-2 * h2) * mom + 2 * (h1 * u1 + h2 * u2) * mass
  rcases mul_eq_zero.1 k with h3 | h3
  · exact absurd (by linarith) hne
  · linarith

/-- energy head `h + u²/2g` lost in the jump, with `q = h₁u₁ = h₂u₂` and `q² = g h₁h₂(h₁+h₂)/2` -/
theorem jump_loss (h1 h2 g q2 : ℝ) (p1 : 0 < h1) (p2 : 0 < h2) (pg : 0 < g) (e : q2 = g * h1 * h2 * (h1 + h2) / 2) :
    (h1 + q2 / h1 ^ 2 / (2 * g)) - (h2 + q2 / h2 ^ 2 / (2 * g)) = (h2 - h1) ^ 3 / (4 * h1 * h2) := by
  rw [e]
  have a := p1.ne'
  have b := p2.ne'
  have c := pg.ne'
  field_simp
  try ring

theorem jump_up (h1 h2 : ℝ) (p1 : 0 < h1) (p2 : 0 < h2) (loss : 0 < (h2 - h1) ^ 3 / (4 * h1 * h2)) : h1 < h2 := by
  by_contra hc
  push_neg at hc
  have : (h2 - h1) ^ 3 / (4 * h1 * h2) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg
    · have : 0 ≤ (h1 - h2) ^ 3 := pow_nonneg (by linarith) 3
      nlinarith
    · positivity
  linarith

theorem froude_three : (3.77 : ℝ) < (Real.sqrt (1 + 8 * 3 ^ 2) - 1) / 2 ∧ (Real.sqrt (1 + 8 * 3 ^ 2) - 1) / 2 < (3.78 : ℝ) := by
  have a : (8.54 : ℝ) < Real.sqrt (1 + 8 * 3 ^ 2) := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have b : Real.sqrt (1 + 8 * 3 ^ 2) < (8.56 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  constructor <;> linarith

theorem speeds : (198 : ℝ) < Real.sqrt (9.81 * 4000) ∧ Real.sqrt (9.81 * 4000) < (199 : ℝ) ∧
    (9.9 : ℝ) < Real.sqrt (9.81 * 10) ∧ Real.sqrt (9.81 * 10) < (9.91 : ℝ) := by
  refine ⟨(Real.lt_sqrt (by norm_num)).2 (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num),
    (Real.lt_sqrt (by norm_num)).2 (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

theorem geostrophic : (1.0 : ℝ) < 1e-4 * 1 * 1e5 / 9.81 ∧ 1e-4 * 1 * 1e5 / 9.81 < (1.1 : ℝ) := by constructor <;> norm_num

theorem greens_law : (4.47 : ℝ) ^ 4 < 4000 / 10 ∧ (4000 / 10 : ℝ) < 4.48 ^ 4 ∧ (20 : ℝ) ^ 2 = 4000 / 10 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num
theorem seiche : (38.3 : ℝ) ^ 2 < 9.81 * 150 ∧ (9.81 * 150 : ℝ) < 38.4 ^ 2 ∧ |(140000 / 38.36 : ℝ) - 3650| < 1 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · rw [abs_lt]; constructor <;> norm_num
theorem bore_speed (s g h1 h2 : ℝ) (p1 : 0 < h1) (hg : 0 < g) (e : h2 / h1 * (h2 / h1 + 1) = 2 * s ^ 2 / (g * h1)) :
    s ^ 2 = g * h2 * (h1 + h2) / (2 * h1) := by
  have a : g * h1 ≠ 0 := (mul_pos hg p1).ne'
  have b : h1 ≠ 0 := p1.ne'
  rw [eq_div_iff a] at e
  have k : h2 / h1 * (h2 / h1 + 1) * (g * h1) = g * h2 * (h1 + h2) / h1 := by field_simp; ring
  rw [k] at e
  have : s ^ 2 = g * h2 * (h1 + h2) / h1 / 2 := by linarith
  rw [this]; ring
theorem bore_numbers : (6.06 : ℝ) ^ 2 < 9.81 * 3 * 5 / 4 ∧ (9.81 * 3 * 5 / 4 : ℝ) < 6.07 ^ 2 := by constructor <;> norm_num
theorem steepening : (4.42 : ℝ) ^ 2 < 9.81 * 2 ∧ (9.81 * 2 : ℝ) < 4.43 ^ 2 ∧ (4.95 : ℝ) ^ 2 < 9.81 * 2.5 ∧
    (9.81 * 2.5 : ℝ) < 4.96 ^ 2 := by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
/-- energy balance over a flat bottom: product rule written out -/
theorem energy_balance (h u g ht hx ut ux : ℝ) (mass : ht + hx * u + h * ux = 0) (mom : ut + u * ux + g * hx = 0) :
    (1 / 2 * ht * u ^ 2 + h * u * ut + g * h * ht)
      + (1 / 2 * hx * u ^ 3 + 3 / 2 * h * u ^ 2 * ux + 2 * g * h * hx * u + g * h ^ 2 * ux) = 0 := by
  linear_combination (h * u) * mom + (g * h + 1 / 2 * u ^ 2) * mass
/-- 2^{2/3} = 1.587 (cube) and the kinematic wave speed 5u/3 -/
theorem flood_wave : (1.587 : ℝ) ^ 3 < 4 ∧ (4 : ℝ) < 1.588 ^ 3 ∧ |(5 / 3 * (1.587 * 0.03162 / 0.03) : ℝ) - 2.79| < 0.01 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.ShallowWaterEquations
