import Mathlib

/-!
# Wave function collapse — קריסת פונקציית הגל

* `degenerate_example`: probability 8/9 and the renormalised state for (2, 2, 1)/3.
* `repeatability`: after collapse, P(Pψ/√p) = Pψ/√p for a projection, so a repeated measurement is certain.
* `stern_gerlach`: up → +x → down has probability 1/4 relative to the first beam, i.e. 1/2 after collapse to +x.
* `zeno_values`, `zeno_bound`: cos²(π/2N)^N ≥ 1 − π²/(4N).
* `purity`: 0.36² + 0.64² = 0.5392; `purity_drop`: a⁴ + b⁴ < 1 unless one weight vanishes.
* `no_signalling`: Bob's reduced matrix is I/2 whether Alice measures 0/1 or +/−.
* `grw_rate`: 10²³ particles at 10⁻¹⁶ per second.

No experimental axiom: no measured number enters. The Ghirardi–Rimini–Weber rate is a model parameter.
**Not checked:** Born's rule (it is an assumption), the interpretations.
-/

namespace WikiPhysics.WaveFunctionCollapse

open Matrix

noncomputable section

theorem degenerate_example : (2 / 3 : ℝ) ^ 2 + (2 / 3) ^ 2 = 8 / 9 ∧ (2 / 3 : ℝ) ^ 2 / (8 / 9) = 1 / 2 := by norm_num

theorem repeatability {E : Type*} [AddCommGroup E] [Module ℂ E] (P : E →ₗ[ℂ] E) (hP : ∀ v, P (P v) = P v) (v : E) (k : ℂ) :
    P (k • P v) = k • P v := by rw [map_smul, hP]

theorem stern_gerlach : (1 / Real.sqrt 2) ^ 2 = 1 / 2 ∧ (1 / Real.sqrt 2) ^ 2 * (1 / Real.sqrt 2) ^ 2 = 1 / 4 := by
  have h : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  exact ⟨h, by rw [h]; norm_num⟩

theorem zeno_one : (Real.cos (Real.pi / 2) ^ 2) ^ 1 = 0 := by simp

theorem zeno_two : (Real.cos (Real.pi / 4) ^ 2) ^ 2 = 1 / 4 := by
  rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem zeno_three : (Real.cos (Real.pi / 6) ^ 2) ^ 3 = 27 / 64 := by
  rw [Real.cos_pi_div_six, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem cos_sq_bound (x : ℝ) : 1 - x ^ 2 ≤ Real.cos x ^ 2 := by
  have h1 := Real.sin_sq_add_cos_sq x
  have h2 : Real.sin x ^ 2 ≤ x ^ 2 := by
    rw [sq_le_sq]; exact Real.abs_sin_le_abs
  linarith

theorem zeno_bound (N : ℕ) (hN : 2 ≤ N) :
    1 - Real.pi ^ 2 / (4 * N) ≤ (Real.cos (Real.pi / (2 * N)) ^ 2) ^ N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set x := Real.pi / (2 * N) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    rw [hx, div_le_one (by positivity)]; nlinarith [Real.pi_lt_d2]
  have hb := one_add_mul_le_pow (a := -x ^ 2) (by nlinarith) N
  have hc : (1 + -x ^ 2) ^ N ≤ (Real.cos x ^ 2) ^ N :=
    pow_le_pow_left₀ (by nlinarith) (by linarith [cos_sq_bound x]) N
  have he : (N : ℝ) * -x ^ 2 = -(Real.pi ^ 2 / (4 * N)) := by
    rw [hx]; first | (field_simp; ring) | field_simp
  linarith

theorem purity : (0.36 : ℝ) ^ 2 + 0.64 ^ 2 = 0.5392 := by norm_num

theorem purity_drop (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (h : p + q = 1) : p ^ 2 + q ^ 2 < 1 := by nlinarith [mul_pos hp hq]

theorem no_signalling :
    (1 / 2 : ℚ) • !![(1 : ℚ), 0; 0, 0] + (1 / 2 : ℚ) • !![(0 : ℚ), 0; 0, 1]
      = (1 / 2 : ℚ) • !![(1 / 2 : ℚ), 1 / 2; 1 / 2, 1 / 2] + (1 / 2 : ℚ) • !![(1 / 2 : ℚ), -(1 / 2); -(1 / 2), 1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

theorem grw_rate : (1e23 : ℝ) * 1e-16 = 1e7 := by norm_num

end

end WikiPhysics.WaveFunctionCollapse
