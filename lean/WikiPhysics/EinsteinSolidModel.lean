import WikiPhysics.Basic

/-!
# Einstein solid (מוצק איינשטיין)

**Experimental axioms:** the molar heat capacity of diamond, as listed in the NIST WebBook:
6.117 J/(mol K) at 298.15 K (Victor 1962) and 5.3078 J/(mol K) at 277.68 K (Desnoyers and Morrison 1958).
The 1 % bars are **ours**; the listing gives no errors. Input: Einstein's temperature 1310 K.
* `einstein_within_error_bar`: the model gives 6.09–6.11 at 298.15 K, inside the bar;
* `classical_excluded`: the classical value `3R = 24.9` is outside;
* `einstein_fails_lower`: at 277.68 K, twenty degrees lower, the same model gives less than 5.07, outside the bar.

Counting: `arrangements` (binomials for 3 oscillators), `shared_quanta` (462 states of two solids),
`multiplicity_ratio` (`Ω(q+1)(q+1) = Ω(q)(q+N)`), and `mean_quanta` (`1 + N/q = y` gives `q/N = 1/(y−1)`).

Not checked: the thermodynamic limit, the low-temperature comparison with the Debye model, and the figure.
* `tiny_temperature` (15/10 and 6/3), `sinh_form` with `classical_bound`: C/(3R) = (x/(2 sinh(x/2)))² written with e^{x/2}; `zero_point`; `amplitude` (square of 0.040 Å).
* `debye_vs_einstein` (12π⁴R/5 = 1944; Debye temperature 2200 K is a rounded value from memory); `copper`: e^{0.8} enters as 2.2255.
-/

namespace WikiPhysics.EinsteinSolidModel

open WikiPhysics

noncomputable section

axiom c298 : ℝ
axiom c278 : ℝ
axiom c298_measured : (pm 6.117 0.06).mem c298
axiom c278_measured : (pm 5.3078 0.053).mem c278

def R3 : ℝ := 3 * 8.314462618
/-- heat capacity at `x = θ/T` -/
def C (x : ℝ) : ℝ := R3 * x ^ 2 * Real.exp x / (Real.exp x - 1) ^ 2

lemma exp_a : (1.73190 : ℝ) < Real.exp (1310 / 298.15 / 8) ∧ Real.exp (1310 / 298.15 / 8) < (1.73192 : ℝ) := by
  have h := Real.exp_bound (x := (1310 / 298.15 / 8 : ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 10) (by norm_num)
  rw [abs_le] at h
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  obtain ⟨h1, h2⟩ := h
  constructor <;> linarith

lemma exp_b : (1.80345 : ℝ) < Real.exp (1310 / 277.68 / 8) ∧ Real.exp (1310 / 277.68 / 8) < (1.80347 : ℝ) := by
  have h := Real.exp_bound (x := (1310 / 277.68 / 8 : ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 10) (by norm_num)
  rw [abs_le] at h
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  obtain ⟨h1, h2⟩ := h
  constructor <;> linarith

lemma pow_form (x : ℝ) : Real.exp x = Real.exp (x / 8) ^ 8 := by
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

lemma y_a : (80.9 : ℝ) < Real.exp (1310 / 298.15) ∧ Real.exp (1310 / 298.15) < (81.0 : ℝ) := by
  obtain ⟨a, b⟩ := exp_a
  rw [pow_form]
  have h1 := pow_lt_pow_left₀ a (by norm_num) (n := 8) (by norm_num)
  have h2 := pow_lt_pow_left₀ b (by positivity) (n := 8) (by norm_num)
  have n1 : (80.9 : ℝ) < 1.73190 ^ 8 := by norm_num
  have n2 : (1.73192 : ℝ) ^ 8 < 81.0 := by norm_num
  constructor <;> linarith

lemma y_b : (111.8 : ℝ) < Real.exp (1310 / 277.68) := by
  obtain ⟨a, _⟩ := exp_b
  rw [pow_form]
  have h1 := pow_lt_pow_left₀ a (by norm_num) (n := 8) (by norm_num)
  have n1 : (111.8 : ℝ) < 1.80345 ^ 8 := by norm_num
  linarith

theorem model_at_298 : (6.09 : ℝ) < C (1310 / 298.15) ∧ C (1310 / 298.15) < (6.11 : ℝ) := by
  obtain ⟨a, b⟩ := y_a
  unfold C R3
  set y := Real.exp (1310 / 298.15) with hy
  have hp : 0 < (y - 1) ^ 2 := by
    have : 0 < y - 1 := by linarith
    positivity
  have k1 : (481.5 : ℝ) < 3 * 8.314462618 * (1310 / 298.15) ^ 2 := by norm_num
  have k2 : 3 * 8.314462618 * (1310 / 298.15) ^ 2 < (481.6 : ℝ) := by norm_num
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem einstein_within_error_bar : (pm 6.117 0.06).mem (C (1310 / 298.15)) := by
  obtain ⟨a, b⟩ := model_at_298
  constructor
  · show (6.117 : ℝ) - 0.06 ≤ C (1310 / 298.15)
    linarith
  · show C (1310 / 298.15) ≤ (6.117 : ℝ) + 0.06
    linarith

theorem classical_excluded : c298 < R3 := by
  have h : c298 ≤ (6.117 : ℝ) + 0.06 := c298_measured.2
  have : (24 : ℝ) < R3 := by unfold R3; norm_num
  linarith

theorem model_at_278 : C (1310 / 277.68) < (5.08 : ℝ) := by
  have a := y_b
  unfold C R3
  set y := Real.exp (1310 / 277.68) with hy
  have hp : 0 < (y - 1) ^ 2 := by
    have : 0 < y - 1 := by linarith
    positivity
  have k2 : 3 * 8.314462618 * (1310 / 277.68) ^ 2 < (555.2 : ℝ) := by norm_num
  rw [div_lt_iff₀ hp]; nlinarith

theorem einstein_fails_lower : C (1310 / 277.68) < c278 := by
  have h : (5.3078 : ℝ) - 0.053 ≤ c278 := c278_measured.1
  linarith [model_at_278]

theorem arrangements : Nat.choose 5 3 = 10 ∧ Nat.choose 3 1 = 3 ∧ Nat.choose 4 2 = 6 ∧ Nat.choose 8 6 = 28 := by decide

theorem shared_quanta : 28 + 63 + 90 + 100 + 90 + 63 + 28 = 462 ∧ Nat.choose 11 6 = 462 ∧ 10 * 10 = 100 := by decide

/-- `Ω(q) = C(q+M, q)` with `M = N − 1` -/
theorem multiplicity_ratio (q M : ℕ) :
    Nat.choose (q + 1 + M) (q + 1) * (q + 1) = Nat.choose (q + M) q * (q + M + 1) := by
  have h := Nat.succ_mul_choose_eq (q + M) q
  simp only [Nat.succ_eq_add_one] at h
  have e : q + 1 + M = q + M + 1 := by ring
  rw [e, ← h]
  ring

theorem mean_quanta (q N y : ℝ) (hq : 0 < q) (hN : 0 < N) (h : 1 + N / q = y) : q / N = 1 / (y - 1) := by
  have : y - 1 = N / q := by linarith
  rw [this]; field_simp

theorem frequency_scale : (27.2 : ℝ) < WikiPhysics.kB * 1310 / WikiPhysics.h / 1e12 ∧
    WikiPhysics.kB * 1310 / WikiPhysics.h / 1e12 < (27.4 : ℝ) := by
  unfold WikiPhysics.kB WikiPhysics.h; constructor <;> norm_num

theorem tiny_temperature : Nat.choose 6 4 = 15 ∧ Nat.choose 5 3 = 10 ∧ Nat.choose 3 1 = 3 ∧ Nat.choose 4 2 = 6 := by decide
/-- with w = e^{x/2}: x² w²/(w² − 1)² = (x/(w − 1/w))² -/
theorem sinh_form (x w : ℝ) (hw : w ≠ 0) (h : w ^ 2 - 1 ≠ 0) : x ^ 2 * w ^ 2 / (w ^ 2 - 1) ^ 2 = (x / (w - 1 / w)) ^ 2 := by
  have e : w - 1 / w = (w ^ 2 - 1) / w := by
    first | (field_simp; done) | (field_simp; ring)
  rw [e, div_div_eq_mul_div, div_pow, mul_pow]
theorem zero_point : |(3 / 2 * 8.314462618 * 1310 / 1000 : ℝ) - 16.3| < 0.1 := by rw [abs_lt]; constructor <;> norm_num
theorem amplitude : (0.0395e-10 : ℝ) ^ 2 < 1.0546e-34 / (1.994e-26 * 1.715e14) * 0.5125 ∧
    1.0546e-34 / (1.994e-26 * 1.715e14) * 0.5125 < (0.0400e-10 : ℝ) ^ 2 := by constructor <;> norm_num

theorem debye_vs_einstein : |(12 * 3.14159 ^ 4 / 5 * 8.314462618 : ℝ) - 1944| < 1 ∧ |(1944 * (100 / 2200) ^ 3 : ℝ) - 0.18| < 0.01 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)
theorem copper : |(24.943 * (0.8 ^ 2 * 2.2255 / (2.2255 - 1) ^ 2) : ℝ) - 23.6| < 0.1 := by rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.EinsteinSolidModel
