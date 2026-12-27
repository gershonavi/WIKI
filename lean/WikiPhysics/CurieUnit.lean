import WikiPhysics.Basic

/-!
# Curie (unit) — קירי (יחידה)

Checks of the conversions and worked examples in the article.

* **Definition (exact).** 1 Ci = 3.7·10¹⁰ Bq; 1 Bq = 27.03 pCi (bounds); 1 Ci = 37 000 Rd.
* **Experimental axiom (bar is ours).** The specific activity of radium-226, 3.66·10¹⁰ Bq/g (the
  value quoted by en.wikipedia as the basis of the 1964 redefinition), with our bar ±0.01·10¹⁰ Bq/g.
* **Within.** A = ln 2 · N_A/(M T½) with M = 226.0254 g/mol and T½ = 1600 years (Julian year
  3.15576·10⁷ s) gives 3.6576·10¹⁰ Bq/g. The half-life and molar mass are standard values quoted
  from memory and enter as definitions; ln 2 is bounded with Mathlib's nine-digit bounds.
  The same number is 0.9885 Ci/g, so one curie is about 1.0116 g of radium-226.
* **Other specific activities** (same formula, inputs from memory): americium-241 (M = 241.0568,
  T½ = 432.2 y) 3.431 Ci/g; the potassium-40 activity of 14 mg (M = 39.964, T½ = 1.248·10⁹ y) is
  about 3713 Bq ≈ 0.1 μCi.
* **Secular equilibrium.** Equal activities λ₁N₁ = λ₂N₂ give m₂/m₁ = (T₂/T₁)(M₂/M₁): the radon in
  equilibrium with 1 g of radium (T_Rn = 3.8235 d) weighs 6.43 μg.
* **Exponential decay bookkeeping.** `activity_halves`: after one half-life the activity λN halves.
-/

namespace WikiPhysics.CurieUnit

open Real

def Ci : ℝ := 3.7e10

theorem bq_in_pci : (27.02e-12 : ℝ) < 1 / Ci ∧ 1 / Ci < (27.03e-12 : ℝ) := by
  unfold Ci; constructor <;> norm_num

theorem ci_in_rd : Ci / 1e6 = 37000 := by unfold Ci; norm_num

/-- Specific activity, Bq per gram: ln 2 · N_A / (M · T½[s]). -/
noncomputable def specificActivity (M Tyears : ℝ) : ℝ :=
  Real.log 2 * NA / (M * (Tyears * 3.15576e7))

axiom saRa226 : ℝ
/-- 3.66e10 Bq/g; the bar ±0.01e10 is ours. -/
axiom saRa226_bar : (pm 3.66e10 0.01e10).mem saRa226

theorem ra226_within_error_bar : (pm 3.66e10 0.01e10).mem (specificActivity 226.0254 1600) := by
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  unfold specificActivity NA pm Bar.mem
  have hd : (0 : ℝ) < 226.0254 * (1600 * 3.15576e7) := by norm_num
  constructor
  · show (3.66e10 : ℝ) - 0.01e10 ≤ Real.log 2 * 6.02214076e23 / (226.0254 * (1600 * 3.15576e7))
    rw [le_div_iff₀ hd]; nlinarith
  · show Real.log 2 * 6.02214076e23 / (226.0254 * (1600 * 3.15576e7)) ≤ (3.66e10 : ℝ) + 0.01e10
    rw [div_le_iff₀ hd]; nlinarith

/-- In curies per gram: between 0.9885 and 0.9886. -/
theorem ra226_ci_per_g :
    (0.9885 : ℝ) < specificActivity 226.0254 1600 / Ci ∧
      specificActivity 226.0254 1600 / Ci < (0.9886 : ℝ) := by
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  unfold specificActivity NA Ci
  rw [div_div]
  have hd : (0 : ℝ) < 226.0254 * (1600 * 3.15576e7) * 3.7e10 := by norm_num
  constructor
  · rw [lt_div_iff₀ hd]; nlinarith
  · rw [div_lt_iff₀ hd]; nlinarith

theorem am241_ci_per_g :
    (3.431 : ℝ) < specificActivity 241.0568 432.2 / Ci ∧
      specificActivity 241.0568 432.2 / Ci < (3.432 : ℝ) := by
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  unfold specificActivity NA Ci
  rw [div_div]
  have hd : (0 : ℝ) < 241.0568 * (432.2 * 3.15576e7) * 3.7e10 := by norm_num
  constructor
  · rw [lt_div_iff₀ hd]; nlinarith
  · rw [div_lt_iff₀ hd]; nlinarith

/-- Activity of 14 mg of potassium-40: between 3712 and 3714 Bq. -/
theorem k40_body :
    (3712 : ℝ) < 0.014 * specificActivity 39.964 1.248e9 ∧
      0.014 * specificActivity 39.964 1.248e9 < (3714 : ℝ) := by
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  unfold specificActivity NA
  have hd : (0 : ℝ) < 39.964 * (1.248e9 * 3.15576e7) := by norm_num
  rw [← mul_div_assoc]
  constructor
  · rw [lt_div_iff₀ hd]; nlinarith
  · rw [div_lt_iff₀ hd]; nlinarith

/-- Secular equilibrium: λ₁N₁ = λ₂N₂ with λ = ln 2/T and N = m N_A/M gives m₂ = m₁(T₂/T₁)(M₂/M₁). -/
theorem secular_equilibrium (m1 M1 M2 T1 T2 : ℝ) (h1 : M1 ≠ 0) (h2 : M2 ≠ 0)
    (hT1 : T1 ≠ 0) (hT2 : T2 ≠ 0) :
    Real.log 2 / T1 * (m1 * NA / M1) =
      Real.log 2 / T2 * ((m1 * (T2 / T1) * (M2 / M1)) * NA / M2) := by
  first | (field_simp; ring) | field_simp

theorem radon_mass :
    (6.42e-6 : ℝ) < 1 * (3.8235 / (1600 * 365.25)) * (222.0176 / 226.0254) ∧
      1 * (3.8235 / (1600 * 365.25)) * (222.0176 / 226.0254) < (6.43e-6 : ℝ) := by
  constructor <;> norm_num

/-- After one half-life the activity halves: λN₀ 2^(−1) = (λN₀)/2. -/
theorem activity_halves (l N0 : ℝ) : l * (N0 * (1 / 2)) = l * N0 / 2 := by ring

end WikiPhysics.CurieUnit
