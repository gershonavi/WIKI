import WikiPhysics.Basic

/-!
# Terminal velocity (מהירות סופית)

Checks of the derivations and worked numbers in the article.

Exact statements:
* `drag_balances_weight`: with `v_t = √(2mg/(ρ A C_d))`, the drag `½ ρ v_t² C_d A` equals `mg`.
* `tanh_solution`: writing `tanh x = (e^{2x} - 1)/(e^{2x} + 1)`, the function
  `v(t) = v_t (E - 1)/(E + 1)` with `E = e^{2gt/v_t}` satisfies
  `dv/dt = g (1 - v²/v_t²)` (Newton's law with quadratic drag).
* `stokes_balance`: `6πμ r v = (4/3)π r³ Δρ g` iff `v = (2/9) Δρ g r²/μ`.
* `mass_per_area_sphere`: `((4/3)π r³ ρ)/(π r²) = (4/3) r ρ`.

Numbers:
* `cda_belly`, `cda_headdown`: `C_dA = 1569.6/3630 ∈ (0.432, 0.433)` m², `1569.6/9720 ∈ (0.161, 0.162)` m²;
  `canopy`: `√(1569.6/(1.2·40)) ∈ (5.71, 5.72)` m/s;
* `time_scale`: `55/9.81 ∈ (5.606, 5.607)` s;
* `fog_drop`: Stokes speed of a 10 μm drop `∈ (0.00301, 0.00302)` m/s; `fog_re`: `Re < 0.0021`;
* `glycerol`: steel ball speed `∈ (0.0101, 0.0102)` m/s;
* `centrifuge`: `(2000π)²·0.07 ∈ (2.76, 2.77)·10⁶ m/s²`;
* `altitude_factor`: `√(1.225/0.018) ∈ (8.2, 8.3)`.

Experiment (one axiom):
* `v_drop` with `v_drop_bar`: terminal speed of a 2 mm water drop in still air,
  ≈ 6.49 m/s (Gunn and Kinzer 1949, quoted from memory). The bar `[6.3, 6.7]` m/s is
  **ours** (about ±3%), not the published uncertainty.
* `stokes_outside_error_bar`: Stokes' law predicts `> 120 m/s` for this drop — excluded.
* `quadratic_within_error_bar`: quadratic drag with `C_d = 0.5` predicts
  `√(8·0.001·1000·9.81/(3·1.2·0.5)) ∈ (6.60, 6.61)` m/s, inside the bar. `C_d = 0.5` is an
  input (a typical sphere value at `Re ~ 10³`), not derived here.

Not checked here: the values of `artanh` (0.549, 1.472, 2.647), `ln cosh`, and the
`coth` solution for a body thrown down.
-/

namespace WikiPhysics.TerminalVelocity

noncomputable section

theorem drag_balances_weight (m g ρ A C : ℝ) (hm : 0 < m) (hg : 0 < g) (hρ : 0 < ρ)
    (hA : 0 < A) (hC : 0 < C) :
    1 / 2 * ρ * (Real.sqrt (2 * m * g / (ρ * A * C))) ^ 2 * C * A = m * g := by
  have hmg : 0 < 2 * m * g := by have := mul_pos hm hg; linarith
  have hpos : 0 ≤ 2 * m * g / (ρ * A * C) := le_of_lt (div_pos hmg (mul_pos (mul_pos hρ hA) hC))
  rw [Real.sq_sqrt hpos]
  have h1 : ρ ≠ 0 := hρ.ne'
  have h2 : A ≠ 0 := hA.ne'
  have h3 : C ≠ 0 := hC.ne'
  first | (field_simp; ring) | field_simp

theorem tanh_solution (vt g t : ℝ) (hvt : 0 < vt) :
    HasDerivAt (fun s => vt * ((Real.exp (2 * g * s / vt) - 1) / (Real.exp (2 * g * s / vt) + 1)))
      (g * (1 - (vt * ((Real.exp (2 * g * t / vt) - 1) / (Real.exp (2 * g * t / vt) + 1))) ^ 2
        / vt ^ 2)) t := by
  have hEpos : 0 < Real.exp (2 * g * t / vt) := Real.exp_pos _
  have hden : Real.exp (2 * g * t / vt) + 1 ≠ 0 := by linarith
  have hvt' : vt ≠ 0 := hvt.ne'
  have hlin : HasDerivAt (fun s => 2 * g * s / vt) (2 * g / vt) t := by
    have := ((hasDerivAt_id t).const_mul (2 * g)).div_const vt
    simpa using this
  have hexp := hlin.exp
  have hnum := hexp.sub_const 1
  have hd := hexp.add_const 1
  have hq := (hnum.div hd hden).const_mul vt
  refine hq.congr_deriv ?_
  first | (field_simp; ring) | field_simp

theorem stokes_balance (μ r v dρ g : ℝ) (hμ : 0 < μ) (hr : 0 < r) :
    6 * Real.pi * μ * r * v = 4 / 3 * Real.pi * r ^ 3 * dρ * g ↔
      v = 2 / 9 * dρ * g * r ^ 2 / μ := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have h1 : μ ≠ 0 := hμ.ne'
  have h2 : r ≠ 0 := hr.ne'
  constructor
  · intro h
    field_simp
    have : 6 * Real.pi * r * (μ * v * 9 - 2 * dρ * g * r ^ 2) = 0 := by linear_combination 9 * h
    have hne : 6 * Real.pi * r ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hpi) h2
    have := (mul_eq_zero.mp this).resolve_left hne
    linarith
  · intro h
    rw [h]; first | (field_simp; ring) | field_simp

theorem mass_per_area_sphere (r ρ : ℝ) (hr : 0 < r) :
    (4 / 3 * Real.pi * r ^ 3 * ρ) / (Real.pi * r ^ 2) = 4 / 3 * r * ρ := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have h2 : r ≠ 0 := hr.ne'
  first | (field_simp; ring) | field_simp

/-! ## Numbers -/

theorem cda_belly : 0.432 < (2 * 80 * 9.81 : ℝ) / (1.2 * 55 ^ 2) ∧ (2 * 80 * 9.81 : ℝ) / (1.2 * 55 ^ 2) < 0.433 := by
  norm_num

theorem cda_headdown : 0.161 < (2 * 80 * 9.81 : ℝ) / (1.2 * 90 ^ 2) ∧ (2 * 80 * 9.81 : ℝ) / (1.2 * 90 ^ 2) < 0.162 := by
  norm_num

theorem canopy : 5.71 < Real.sqrt (1569.6 / (1.2 * 40)) ∧ Real.sqrt (1569.6 / (1.2 * 40)) < 5.72 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem time_scale : 5.606 < (55 : ℝ) / 9.81 ∧ (55 : ℝ) / 9.81 < 5.607 := by norm_num

def vStokes (d : ℝ) : ℝ := 1000 * 9.81 * d ^ 2 / (18 * 1.81e-5)

theorem fog_drop : 0.00301 < vStokes 1e-5 ∧ vStokes 1e-5 < 0.00302 := by
  unfold vStokes; constructor <;> norm_num

theorem fog_re : 1.2 * vStokes 1e-5 * 1e-5 / 1.81e-5 < 0.0021 := by
  unfold vStokes; norm_num

theorem glycerol : 0.0101 < (6540 * 9.81 * 4e-6 : ℝ) / (18 * 1.41) ∧
    (6540 * 9.81 * 4e-6 : ℝ) / (18 * 1.41) < 0.0102 := by norm_num

theorem centrifuge : 2.76e6 < (2000 * Real.pi) ^ 2 * 0.07 ∧ (2000 * Real.pi) ^ 2 * 0.07 < 2.77e6 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor <;> nlinarith

theorem altitude_factor : 8.2 < Real.sqrt (1.225 / 0.018) ∧ Real.sqrt (1.225 / 0.018) < 8.3 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-! ## Experiment: a 2 mm raindrop -/

/-- Terminal speed of a 2 mm water drop in still air, m/s. -/
axiom v_drop : ℝ
/-- Our bar around the Gunn–Kinzer value ≈ 6.49 m/s. -/
axiom v_drop_bar : (⟨6.3, 6.7⟩ : Bar).mem v_drop

def vQuadratic : ℝ := Real.sqrt (8 * 0.001 * 1000 * 9.81 / (3 * 1.2 * 0.5))

theorem stokes_outside_error_bar : (⟨6.3, 6.7⟩ : Bar).hi < vStokes 0.002 := by
  unfold vStokes; norm_num

theorem quadratic_bounds : 6.60 < vQuadratic ∧ vQuadratic < 6.61 := by
  unfold vQuadratic; constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem quadratic_within_error_bar : (⟨6.3, 6.7⟩ : Bar).mem vQuadratic := by
  obtain ⟨h1, h2⟩ := quadratic_bounds
  exact ⟨by linarith, by linarith⟩

end

end WikiPhysics.TerminalVelocity
