import WikiPhysics.Basic

/-!
# Magnetization — מגנוט

* `bound_current_slice`: a slice of moment M·A·dz is a loop of current M·dz.
* `two_level`: (eˣ − e⁻ˣ)/(eˣ + e⁻ˣ) = tanh x; `no_order_above_Tc`: for T ≥ T_c the equation m = tanh(T_c m / T) has only
  the solution 0 (stated for m ≥ 0, through tanh y < y).
* `norm_conserved`: the Landau–Lifshitz–Gilbert right-hand side is orthogonal to M (component form).
* `axis_field_*`: the numbers of the cylindrical magnet; `levitation`: B dB/dz for water.

**Experimental axiom**: the low-temperature saturation magnetization of magnetite, 5.1e5 ± 0.15e5 A/m. The central value is
the usual handbook value; the bar is OURS. `magnetite_within_error_bar`: Néel's count of 4 Bohr magnetons per formula unit, with 8
units in a cubic cell of 0.8394 nm, falls in the bar; `parallel_excluded`: 14 magnetons per unit do not.
The Bohr magneton is entered as 9.2740e-24 J/T.

**Not checked:** the vector identities K = M × n and J = ∇ × M in general, the mean-field value 0.9575, hysteresis.
-/

namespace WikiPhysics.Magnetization

noncomputable section

theorem bound_current_slice (M A dz : ℝ) (hA : A ≠ 0) : (M * (A * dz)) / A = M * dz := by
  field_simp

theorem two_level (x : ℝ) :
    (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)) = Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have h : Real.exp x + Real.exp (-x) ≠ 0 := by positivity
  first | (field_simp; ring) | field_simp

theorem no_order_above_Tc (m r : ℝ) (hr : r ≤ 1) (hm : 0 ≤ m)
    (key : ∀ y : ℝ, 0 < y → Real.tanh y < y) (hr0 : 0 < r) (h : m = Real.tanh (r * m)) : m = 0 := by
  by_contra hne
  have hp : 0 < m := lt_of_le_of_ne hm (Ne.symm hne)
  have h1 := key (r * m) (by positivity)
  have h2 : r * m ≤ 1 * m := mul_le_mul_of_nonneg_right hr hm
  linarith

theorem norm_conserved (a b c x y z : ℝ) :
    a * (b * z - c * y) + b * (c * x - a * z) + c * (a * y - b * x) = 0 := by ring

theorem permanent_magnet : 954000 < 1.2 / (4 * Real.pi * 1e-7) ∧ 1.2 / (4 * Real.pi * 1e-7) < 956000 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp : 0 < 4 * Real.pi * 1e-7 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem axis_field_face : 0.536 < 0.6 * (1 / Real.sqrt 1.25) ∧ 0.6 * (1 / Real.sqrt 1.25) < 0.538 := by
  have a : (1.1180 : ℝ) < Real.sqrt 1.25 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have b : Real.sqrt 1.25 < 1.1181 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hp : 0 < Real.sqrt 1.25 := by linarith
  rw [mul_one_div]
  constructor
  · rw [lt_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; linarith

theorem levitation : |4 * 3.14159265 * 1e-7 * 9807 / 9.05e-6 - (1362 : ℝ)| < 1 := by
  rw [abs_lt]; constructor <;> norm_num

/-- Bohr magneton, J/T (rounded) -/
def muB : ℝ := 9.2740e-24
/-- formula units of magnetite per cubic metre -/
def nMag : ℝ := 8 / (0.8394e-9) ^ 3

/-- low-temperature saturation magnetization of magnetite, A/m -/
axiom M_magnetite : ℝ
/-- 5.1e5 ± 0.15e5 A/m (handbook value; the bar is ours) -/
axiom M_magnetite_bar : (pm 5.1e5 0.15e5).mem M_magnetite

theorem magnetite_within_error_bar : (pm 5.1e5 0.15e5).mem (nMag * 4 * muB) := by
  unfold nMag muB; constructor <;> norm_num [pm]

theorem parallel_excluded : M_magnetite < nMag * 14 * muB := by
  obtain ⟨_, b⟩ := M_magnetite_bar
  simp only [pm] at b
  have : (1.7e6 : ℝ) < nMag * 14 * muB := by unfold nMag muB; norm_num
  linarith

end

end WikiPhysics.Magnetization
