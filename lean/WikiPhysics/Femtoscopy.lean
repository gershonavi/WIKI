import WikiPhysics.Basic

/-!
# Femtoscopy (פמטוסקופיה)

* **Measured values (axioms; the bars are ours).** For central Au+Au collisions at
  √s_NN = 200 GeV and pion pairs with k_T ≈ 0.3 GeV/c (STAR and PHENIX), the radii `R_out` and
  `R_side` are both "about 5–6 fm". We do not quote the published values from memory; instead
  both are axioms in the deliberately wide interval `5.5 ± 1.0 fm`. This bar is **ours**.
* **Theory vs experiment.** With `R_out² = R_side² + β_T² Δτ²` (equal spatial out/side widths,
  no x–t correlation) and `β_T ≥ 0.9`:
  - `duration_within_error_bar`: any emission duration compatible with the bars is below
    5.3 fm/c;
  - `long_emission_outside_error_bar`: a source with `Δτ ≥ 10 fm/c` (a long-lived mixed phase)
    predicts `R_out > 6.5 fm`, outside the bar — the "HBT puzzle" exclusion.
* **Exact algebra.** `two_wave_interference`: `(cos a + cos b)² + (sin a + sin b)² = 2 + 2cos(a−b)`
  (the `1 + cos(q·r)` of symmetrised plane waves); `gaussian_pair_width`: the variances of two
  independent Gaussians add (`R² + R² = 2R²`, and `2R²/2 = R²` in the exponent);
  `duration_formula`: `Δτ = √(R_out² − R_side²)/β` solves the out–side relation;
  `makhlin_sinyukov`: `τ = R_long √(m_T/T)` inverts `R_long = τ √(T/m_T)`.
* **Numbers.** `m_T = √(0.3² + 0.1396²) ∈ (0.3308, 0.3309)` GeV and `β_T ∈ (0.906, 0.907)`;
  `Δτ = √(36 − 30.25)/0.907 ∈ (2.64, 2.65)` fm/c; `τ_f = 6 √(0.331/0.12) ∈ (9.96, 9.97)` fm/c;
  `C(20 MeV) = 1 + 0.5 e^{−x}` with `x = (20 · 5/197.327)² ∈ (0.2568, 0.2569)` lies in
  (1.37, 1.395) (via `e^x ≥ (1 + x/2)²`); the pion-pair Bohr radius `197.327/(α · 69.79) ∈ (387.4, 387.6)` fm using
  `α ≈ 1/137.036`; the gold radius estimate `1.2 · 197^{1/3} ∈ (6.98, 6.99)` (cube bounds).
* **Not checked.** The Koonin–Pratt equation itself, the Gaussian Fourier integral, the
  Gamow-factor value 0.849, the flow formula for `R_side(m_T)`, and the LHC numbers.
-/

namespace WikiPhysics.Femtoscopy
open WikiPhysics

noncomputable section

/-! ## Measured radii (our bars) -/

/-- `R_out`, fm (central Au+Au, 200 GeV, k_T ≈ 0.3 GeV/c). -/
axiom Rout : ℝ
/-- `5.5 ± 1.0 fm` (our wide bar). -/
axiom Rout_bar : (pm 5.5 1.0).mem Rout

/-- `R_side`, fm (same data set). -/
axiom Rside : ℝ
/-- `5.5 ± 1.0 fm` (our wide bar). -/
axiom Rside_bar : (pm 5.5 1.0).mem Rside

theorem duration_within_error_bar (β Δτ : ℝ) (hβ : 0.9 ≤ β) (hτ : 0 ≤ Δτ)
    (hrel : Rout ^ 2 = Rside ^ 2 + β ^ 2 * Δτ ^ 2) : Δτ < 5.3 := by
  obtain ⟨o1, o2⟩ := Rout_bar
  obtain ⟨s1, s2⟩ := Rside_bar
  simp only [pm] at o1 o2 s1 s2
  have ho : Rout ^ 2 ≤ 6.5 ^ 2 := by nlinarith
  have hs : (4.5 : ℝ) ^ 2 ≤ Rside ^ 2 := by nlinarith
  have hb : (0.81 : ℝ) ≤ β ^ 2 := by nlinarith
  have hm : 0.81 * Δτ ^ 2 ≤ β ^ 2 * Δτ ^ 2 := mul_le_mul_of_nonneg_right hb (sq_nonneg Δτ)
  have key : 0.81 * Δτ ^ 2 ≤ 22 := by nlinarith
  by_contra hc; push_neg at hc
  nlinarith

theorem long_emission_outside_error_bar (β Δτ : ℝ) (hβ : 0.9 ≤ β) (hτ : 10 ≤ Δτ) :
    ¬ (pm 5.5 1.0).mem (Real.sqrt (Rside ^ 2 + β ^ 2 * Δτ ^ 2)) := by
  obtain ⟨s1, _⟩ := Rside_bar
  simp only [pm] at s1
  rintro ⟨_, h2⟩
  have h2' : Real.sqrt (Rside ^ 2 + β ^ 2 * Δτ ^ 2) ≤ 5.5 + 1.0 := h2
  have hs : (4.5 : ℝ) ^ 2 ≤ Rside ^ 2 := by nlinarith
  have hb : (0.81 : ℝ) ≤ β ^ 2 := by nlinarith
  have ht : (100 : ℝ) ≤ Δτ ^ 2 := by nlinarith
  have hbt0 : (0.81 : ℝ) * 100 ≤ β ^ 2 * Δτ ^ 2 := mul_le_mul hb ht (by norm_num) (sq_nonneg β)
  have hbt : (81 : ℝ) ≤ β ^ 2 * Δτ ^ 2 := by linarith
  have hlt : (6.5 : ℝ) < Real.sqrt (Rside ^ 2 + β ^ 2 * Δτ ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith
  linarith

/-! ## Exact algebra -/

theorem two_wave_interference (a b : ℝ) :
    (Real.cos a + Real.cos b) ^ 2 + (Real.sin a + Real.sin b) ^ 2 = 2 + 2 * Real.cos (a - b) := by
  rw [Real.cos_sub]
  linear_combination Real.sin_sq_add_cos_sq a + Real.sin_sq_add_cos_sq b

theorem gaussian_pair_width (R q : ℝ) : q ^ 2 * (R ^ 2 + R ^ 2) / 2 = q ^ 2 * R ^ 2 := by ring

theorem duration_formula (Ro Rs β : ℝ) (hβ : 0 < β) (h : Rs ^ 2 ≤ Ro ^ 2) :
    Ro ^ 2 = Rs ^ 2 + β ^ 2 * (Real.sqrt (Ro ^ 2 - Rs ^ 2) / β) ^ 2 := by
  have hs : Real.sqrt (Ro ^ 2 - Rs ^ 2) ^ 2 = Ro ^ 2 - Rs ^ 2 := Real.sq_sqrt (by linarith)
  have hb : β ≠ 0 := hβ.ne'
  rw [div_pow, hs]
  first | (field_simp; ring) | field_simp

theorem makhlin_sinyukov (τ T mT : ℝ) (hT : 0 < T) (hm : 0 < mT) (hτ : 0 ≤ τ) :
    τ * Real.sqrt (T / mT) * Real.sqrt (mT / T) = τ := by
  have hT0 : T ≠ 0 := hT.ne'
  have hm0 : mT ≠ 0 := hm.ne'
  rw [mul_assoc, ← Real.sqrt_mul (div_nonneg hT.le hm.le) (mT / T)]
  have : T / mT * (mT / T) = 1 := by field_simp
  rw [this, Real.sqrt_one, mul_one]

/-! ## Numbers -/

theorem mT_bounds : (0.3308 : ℝ) < Real.sqrt (0.3 ^ 2 + 0.1396 ^ 2) ∧
    Real.sqrt (0.3 ^ 2 + 0.1396 ^ 2) < 0.3309 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem betaT_bounds : (0.906 : ℝ) < 0.3 / 0.3309 ∧ (0.3 / 0.3308 : ℝ) < 0.907 := by
  constructor <;> norm_num

theorem duration_example : (2.64 : ℝ) < Real.sqrt (36 - 30.25) / 0.907 ∧
    Real.sqrt (36 - 30.25) / 0.907 < 2.65 := by
  have a1 : (2.3979 : ℝ) < Real.sqrt (36 - 30.25) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have a2 : Real.sqrt (36 - 30.25) < (2.3980 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

theorem freezeout_time : (9.96 : ℝ) < 6 * Real.sqrt (0.331 / 0.12) ∧ 6 * Real.sqrt (0.331 / 0.12) < 9.97 := by
  have a1 : (1.6608 : ℝ) < Real.sqrt (0.331 / 0.12) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have a2 : Real.sqrt (0.331 / 0.12) < (1.6609 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

theorem exponent_20MeV : (0.2568 : ℝ) < (20 * 5 / 197.327) ^ 2 ∧ (20 * 5 / 197.327 : ℝ) ^ 2 < 0.2569 := by
  constructor <;> norm_num

theorem C_20MeV (x : ℝ) (hx1 : 0.2568 < x) (hx2 : x < 0.2569) :
    1.37 < 1 + 0.5 * Real.exp (-x) ∧ 1 + 0.5 * Real.exp (-x) < 1.395 := by
  have lo := Real.add_one_le_exp (-x)
  have h2 : Real.exp x = Real.exp (x / 2) ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  have h3 : 1 + x / 2 ≤ Real.exp (x / 2) := by
    have := Real.add_one_le_exp (x / 2); linarith
  have h4 : (1 + x / 2) ^ 2 ≤ Real.exp (x / 2) ^ 2 :=
    pow_le_pow_left₀ (by linarith) h3 2
  have hq' : (1.2730 : ℝ) < Real.exp x := by rw [h2]; nlinarith
  have hprod : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have hpos : 0 < Real.exp (-x) := Real.exp_pos _
  have hup : Real.exp (-x) < 0.7856 := by
    by_contra hc; push_neg at hc
    have := mul_le_mul_of_nonneg_left hc (le_of_lt (lt_trans (by norm_num) hq'))
    nlinarith
  constructor
  · linarith
  · linarith

theorem bohr_radius_pions : (387.4 : ℝ) < 197.327 / (1 / 137.036 * 69.79) ∧
    (197.327 / (1 / 137.036 * 69.79) : ℝ) < 387.6 := by
  constructor <;> norm_num

theorem gold_radius (r : ℝ) (hr : 0 < r) (h3 : r ^ 3 = 1.2 ^ 3 * 197) : 6.98 < r ∧ r < 6.99 := by
  constructor
  · by_contra hc; push_neg at hc
    have := pow_le_pow_left₀ hr.le hc 3
    nlinarith
  · by_contra hc; push_neg at hc
    have := pow_le_pow_left₀ (by norm_num) hc 3
    nlinarith

end

end WikiPhysics.Femtoscopy
