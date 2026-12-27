import WikiPhysics.Basic

/-!
# Probability amplitude (משרעת הסתברות)

Checks of the derivations and worked numbers in the article.

* `normSq_example`, `normalisation_example`: `|1+2i|² = 5`, `|1+2i|² + |2|² = 9`, so the
  normalised probabilities are `5/9` and `4/9`.
* `box_quarter`, `box_quarter_value`: in the box ground state (`L = 1`)
  `∫₀^{1/4} 2 sin²(πx) dx = 1/4 − 1/(2π) ∈ (0.0908, 0.0909)`, proved with the fundamental theorem
  of calculus from the antiderivative `x − sin(2πx)/(2π)`.
* `spin_eigen_row1`, `spin_eigen_row2`: the two rows of the eigenvalue equation for `|+n⟩`
  (the trigonometric subtraction formulas); `spin_prob`: `cos²(θ/2) = (1 + cos θ)/2`;
  `spin_60`: `cos²(π/6) = 3/4`.
* `polarizer_45`, `three_polarizers`: `cos²(π/4) = 1/2` and `(1/2)³ = 1/8`.
* `interference`: `|z + w|² = |z|² + |w|² + 2 Re(z w̄)` (Mathlib's `Complex.normSq_add`);
  `interference_bounds`: `(a − b)² ≤ a² + b² + 2ab cos δ ≤ (a + b)²` for `a, b ≥ 0`;
  `interference_example`, `visibility_example`: for `0.6, 0.4` the range is `[0.04, 1]` and the
  visibility `0.96/1.04 ∈ (0.923, 0.924)`.
* `fringe_example`: `λL/d = 6` mm for `600 nm, 1 m, 0.1 mm`.
* `overlap_integral`, `overlap_value`: `∫₀^{1/2} 2 sin(πx) sin(2πx) dx = 4/(3π) ∈ (0.4244, 0.4245)`
  (antiderivative `(4/(3π)) sin³(πx)`), the amplitude of the oscillation of `P_left(t)`.
* `E1_box_eV`, `beat_period`: for an electron in a 1 nm box `E₁ ∈ (0.375, 0.377)` eV and
  `h/(3E₁) ∈ (3.6, 3.7)` fs (exact `h`, `e`; `mₑ` rounded to `9.109e-31` kg, a definition).
* `bell_not_product`: no `a, b, c, d` (complex) give `ac = k`, `ad = 0`, `bc = 0`, `bd = k` with
  `k ≠ 0`; hence the Bell state is entangled.

No experimental axiom: the article states no measured quantity; its numbers are worked examples
of the Born rule.
-/

namespace WikiPhysics.ProbabilityAmplitude

noncomputable section

theorem normSq_example : Complex.normSq (1 + 2 * Complex.I) = 5 := by
  rw [Complex.normSq_apply]; simp; norm_num

theorem normalisation_example :
    Complex.normSq (1 + 2 * Complex.I) + Complex.normSq 2 = 9 ∧
      Complex.normSq (1 + 2 * Complex.I) / 9 = 5 / 9 ∧ Complex.normSq 2 / 9 = 4 / 9 := by
  have h2 : Complex.normSq (2 : ℂ) = 4 := by rw [Complex.normSq_apply]; simp; norm_num
  rw [normSq_example, h2]
  norm_num

theorem box_quarter :
    ∫ x in (0 : ℝ)..(1 / 4), 2 * Real.sin (Real.pi * x) ^ 2 = 1 / 4 - 1 / (2 * Real.pi) := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 4),
      HasDerivAt (fun x => x - Real.sin (2 * Real.pi * x) / (2 * Real.pi))
        (2 * Real.sin (Real.pi * x) ^ 2) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => 2 * Real.pi * x) (2 * Real.pi) x := by
      simpa using (hasDerivAt_id' x).const_mul (2 * Real.pi)
    have h2 := (h1.sin).div_const (2 * Real.pi)
    have h3 := (hasDerivAt_id' x).sub h2
    convert h3 using 1
    rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.cos_two_mul, Real.sin_sq]
    first | (field_simp; ring) | field_simp | ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by apply Continuous.intervalIntegrable; fun_prop)]
  show (1 / 4 : ℝ) - Real.sin (2 * Real.pi * (1 / 4)) / (2 * Real.pi)
      - (0 - Real.sin (2 * Real.pi * 0) / (2 * Real.pi)) = _
  rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  simp

theorem box_quarter_value :
    (0.0908 : ℝ) < 1 / 4 - 1 / (2 * Real.pi) ∧ 1 / 4 - 1 / (2 * Real.pi) < (0.0909 : ℝ) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp : 0 < 2 * Real.pi := by positivity
  have e1 : 1 / (2 * Real.pi) < 1 / (2 * 3.1415) := by
    apply one_div_lt_one_div_of_lt (by norm_num); linarith
  have e2 : 1 / (2 * 3.1416) < 1 / (2 * Real.pi) := by
    apply one_div_lt_one_div_of_lt hp; linarith
  constructor
  · norm_num at e1 ⊢; linarith
  · norm_num at e2 ⊢; linarith

theorem spin_eigen_row1 (θ : ℝ) :
    Real.cos θ * Real.cos (θ / 2) + Real.sin θ * Real.sin (θ / 2) = Real.cos (θ / 2) := by
  rw [← Real.cos_sub]; congr 1; ring

theorem spin_eigen_row2 (θ : ℝ) :
    Real.sin θ * Real.cos (θ / 2) - Real.cos θ * Real.sin (θ / 2) = Real.sin (θ / 2) := by
  rw [← Real.sin_sub]; congr 1; ring

theorem spin_prob (θ : ℝ) : Real.cos (θ / 2) ^ 2 = (1 + Real.cos θ) / 2 := by
  rw [Real.cos_sq, show 2 * (θ / 2) = θ by ring]; ring

theorem spin_60 : Real.cos (Real.pi / 6) ^ 2 = 3 / 4 := by
  rw [Real.cos_pi_div_six, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem polarizer_45 : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
  rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem three_polarizers : (1 / 2 : ℝ) * Real.cos (Real.pi / 4) ^ 2 * Real.cos (Real.pi / 4) ^ 2 = 1 / 8 := by
  rw [polarizer_45]; norm_num

theorem interference (z w : ℂ) :
    Complex.normSq (z + w) = Complex.normSq z + Complex.normSq w + 2 * (z * (starRingEnd ℂ) w).re :=
  Complex.normSq_add z w

theorem interference_bounds (a b δ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a - b) ^ 2 ≤ a ^ 2 + b ^ 2 + 2 * a * b * Real.cos δ ∧
      a ^ 2 + b ^ 2 + 2 * a * b * Real.cos δ ≤ (a + b) ^ 2 := by
  have h1 := Real.neg_one_le_cos δ
  have h2 := Real.cos_le_one δ
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  constructor <;> nlinarith

theorem interference_example :
    ((0.6 : ℝ) - 0.4) ^ 2 = 0.04 ∧ ((0.6 : ℝ) + 0.4) ^ 2 = 1 ∧ (0.6 : ℝ) ^ 2 + 0.4 ^ 2 = 0.52 := by
  norm_num

theorem visibility_example : (0.923 : ℝ) < 0.96 / 1.04 ∧ 0.96 / 1.04 < (0.924 : ℝ) := by
  constructor <;> norm_num

theorem fringe_example : (6e-7 : ℝ) * 1 / 1e-4 = 6e-3 := by norm_num

theorem overlap_integral :
    ∫ x in (0 : ℝ)..(1 / 2), 2 * Real.sin (Real.pi * x) * Real.sin (2 * Real.pi * x)
      = 4 / (3 * Real.pi) := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 2),
      HasDerivAt (fun x => 4 / (3 * Real.pi) * Real.sin (Real.pi * x) ^ 3)
        (2 * Real.sin (Real.pi * x) * Real.sin (2 * Real.pi * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => Real.pi * x) Real.pi x := by
      simpa using (hasDerivAt_id' x).const_mul Real.pi
    have h3 := ((h1.sin).pow 3).const_mul (4 / (3 * Real.pi))
    convert h3 using 1
    rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.sin_two_mul]
    first | (norm_num; field_simp; ring) | (field_simp; ring) | (norm_num; field_simp) | (norm_num; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by apply Continuous.intervalIntegrable; fun_prop)]
  show 4 / (3 * Real.pi) * Real.sin (Real.pi * (1 / 2)) ^ 3
      - 4 / (3 * Real.pi) * Real.sin (Real.pi * 0) ^ 3 = _
  rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  simp

theorem overlap_value : (0.4244 : ℝ) < 4 / (3 * Real.pi) ∧ 4 / (3 * Real.pi) < (0.4245 : ℝ) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp : 0 < 3 * Real.pi := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-- Electron mass rounded to four digits, kg (a definition, not a measurement). -/
def me : ℝ := 9.109e-31

/-- Ground-state energy of an electron in a 1 nm box, in eV. -/
def E1eV : ℝ := WikiPhysics.h ^ 2 / (8 * me * (1e-9) ^ 2) / WikiPhysics.e

theorem E1_box_eV : (0.375 : ℝ) < E1eV ∧ E1eV < 0.377 := by
  constructor <;> norm_num [E1eV, me, WikiPhysics.h, WikiPhysics.e]

theorem beat_period :
    (3.6e-15 : ℝ) < WikiPhysics.h / (3 * (WikiPhysics.h ^ 2 / (8 * me * (1e-9) ^ 2))) ∧
      WikiPhysics.h / (3 * (WikiPhysics.h ^ 2 / (8 * me * (1e-9) ^ 2))) < 3.7e-15 := by
  constructor <;> norm_num [me, WikiPhysics.h]

theorem bell_not_product (a b c d k : ℂ) (hk : k ≠ 0) :
    ¬ (a * c = k ∧ a * d = 0 ∧ b * c = 0 ∧ b * d = k) := by
  rintro ⟨h1, h2, _, h4⟩
  rcases mul_eq_zero.mp h2 with ha | hd
  · rw [ha, zero_mul] at h1; exact hk h1.symm
  · rw [hd, mul_zero] at h4; exact hk h4.symm

end

end WikiPhysics.ProbabilityAmplitude
