import WikiPhysics.Basic

/-!
# Boltzmann's inequality (אי-שוויון בולצמן)

**No experimental axiom**: a mathematical property of the collision integral.

Checks:
* `key_inequality`: `(x − y)(ln x − ln y) ≥ 0` for `x, y > 0` — the
  symmetrized integrand;
* `key_equality_iff`: it vanishes iff `x = y` (detailed balance);
* `carleman_dH`: in the Carleman model `u̇ = v² − u²`, `v̇ = u² − v²`, the
  rate `(ln u − ln v)(v² − u²)` equals `−(u+v)(u−v)(ln u − ln v)` and is `≤ 0`;
* `carleman_w`: `ẇ = 2(v² − u²) = −2(u+v) w` with `w = u − v`;
* `example_value`: `(0.2 − 1.8)·ln(0.2/1.8) > 3.4` (the article's value is 3.52).
-/

namespace WikiPhysics.BoltzmannInequality

theorem key_inequality (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    0 ≤ (x - y) * (Real.log x - Real.log y) := by
  rcases le_total x y with h | h
  · have : Real.log x ≤ Real.log y := Real.log_le_log hx h
    nlinarith
  · have : Real.log y ≤ Real.log x := Real.log_le_log hy h
    nlinarith

theorem key_equality_iff (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (x - y) * (Real.log x - Real.log y) = 0 ↔ x = y := by
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h1
    · linarith
    · have : Real.log x = Real.log y := by linarith
      exact Real.log_injOn_pos (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr hy) this
  · intro h; rw [h]; ring

theorem carleman_dH (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    (Real.log u - Real.log v) * (v ^ 2 - u ^ 2)
      = -(u + v) * ((u - v) * (Real.log u - Real.log v)) ∧
    (Real.log u - Real.log v) * (v ^ 2 - u ^ 2) ≤ 0 := by
  have e : (Real.log u - Real.log v) * (v ^ 2 - u ^ 2)
      = -(u + v) * ((u - v) * (Real.log u - Real.log v)) := by ring
  refine ⟨e, ?_⟩
  rw [e]
  have := key_inequality u v hu hv
  have : 0 < u + v := by linarith
  nlinarith

theorem carleman_w (u v : ℝ) : 2 * (v ^ 2 - u ^ 2) = -2 * (u + v) * (u - v) := by ring

theorem example_value : 3.4 < (0.2 - 1.8) * Real.log (0.2 / 1.8) := by
  have h : Real.log (0.2 / 1.8) = -Real.log 9 := by
    rw [show (0.2 : ℝ) / 1.8 = (9 : ℝ)⁻¹ by norm_num, Real.log_inv]
  rw [h]
  have key : (2.125 : ℝ) < Real.log 9 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have he := Real.exp_one_lt_d9
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    have hsplit : Real.exp 2.125 = Real.exp 1 * Real.exp 1 * Real.exp 0.125 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    have h2 : 1 - 0.125 ≤ Real.exp (-0.125) := by
      have := Real.add_one_le_exp (-0.125 : ℝ); linarith
    have hprod : Real.exp 0.125 * Real.exp (-0.125) = 1 := by
      rw [← Real.exp_add]; norm_num
    have hq : 0 < Real.exp 0.125 := Real.exp_pos _
    have up : Real.exp 0.125 * (1 - 0.125) ≤ 1 := by
      calc Real.exp 0.125 * (1 - 0.125) ≤ Real.exp 0.125 * Real.exp (-0.125) :=
            mul_le_mul_of_nonneg_left h2 hq.le
        _ = 1 := hprod
    have hsq : Real.exp 1 * Real.exp 1 < 2.7182818286 * 2.7182818286 := by nlinarith
    rw [hsplit]
    nlinarith
  nlinarith

end WikiPhysics.BoltzmannInequality
