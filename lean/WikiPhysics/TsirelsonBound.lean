import WikiPhysics.Basic

/-!
# Tsirelson's bound (חסם צירלסון)

**Experimental axiom:** Poh, Joshi, Cere, Cabello and Kurtsiefer, PRL 115, 180408 (2015):
`S = 2.82759 ± 0.00051` (published one-sigma error), an entangled-photon-pair experiment.
* `local_excluded`: the local bound 2 lies outside the bar;
* `grinbaum_excluded`: Grinbaum's proposed bound 2.82537 lies outside the bar;
* `measured_below_tsirelson`: every value in the bar is below `2√2`;
* `tsirelson_within_two_error_bars`: `2√2` lies inside the bar of twice the width (the doubling is
  ours; the difference is about 1.6 sigma, so `2√2` is *not* inside the one-sigma bar).

Exact checks:
* `chsh_square`: in any (noncommutative) ring, if `A₀² = A₁² = B₀² = B₁² = 1` and every `A`
  commutes with every `B`, then for `S = A₀B₀ + A₀B₁ + A₁B₀ − A₁B₁`,
  `S² = 1+1+1+1 − [A₀, A₁][B₀, B₁]` (the Khalfin–Tsirelson–Landau identity);
* `norm_step`: a real `s` with `s² ≤ 8` satisfies `s ≤ 2√2`;
* `eigenvector`, `max_value`: for the optimal settings `S = √2 (Z⊗Z + X⊗X)`; the matrix
  `Z⊗Z + X⊗X` maps `(1,0,0,1)` to twice itself, and `√2·2 = 2√2`;
* `quantum_disc`: for a unit vector `(a, b)`, `(a p − b q)² + (a q + b p)² = p² + q²` (the algebra
  behind the disc `S² + S'² ≤ 8`);
* `information_causality`: `2E² ≤ 1` implies `4E ≤ 2√2`;
* `game_values`: `1/2 + 2/8 = 3/4` and `0.853 < 1/2 + 2√2/8 < 0.854`;
* `chained_three`: `6 cos(π/6) = 3√3` lies between 5.19 and 5.20, above the local bound 4.

Not checked: the operator-norm inequality `‖[A₀, A₁]‖ ≤ 2` in Hilbert space, the general chained
bound, I₃₃₂₂, the no-signalling polytope, MIP* = RE, and the figure.
-/

namespace WikiPhysics.TsirelsonBound

open WikiPhysics

/-- Poh et al. 2015. -/
axiom S : ℝ
axiom S_measured : (pm 2.82759 0.00051).mem S

lemma sqrt2_bounds : (1.414213 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < (1.414214 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem local_excluded : ¬ (pm 2.82759 0.00051).mem 2 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem grinbaum_excluded : ¬ (pm 2.82759 0.00051).mem 2.82537 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem measured_below_tsirelson : S < 2 * Real.sqrt 2 := by
  obtain ⟨a, _⟩ := sqrt2_bounds
  obtain ⟨_, h2⟩ := S_measured
  have h3 : S ≤ (2.82759 : ℝ) + 0.00051 := h2
  linarith

theorem tsirelson_within_two_error_bars : (pm 2.82759 (2 * 0.00051)).mem (2 * Real.sqrt 2) := by
  obtain ⟨a, b⟩ := sqrt2_bounds
  constructor
  · show (2.82759 : ℝ) - 2 * 0.00051 ≤ 2 * Real.sqrt 2; linarith
  · show 2 * Real.sqrt 2 ≤ (2.82759 : ℝ) + 2 * 0.00051; linarith

theorem chsh_square {R : Type*} [Ring R] (A₀ A₁ B₀ B₁ : R)
    (a0 : A₀ * A₀ = 1) (a1 : A₁ * A₁ = 1) (b0 : B₀ * B₀ = 1) (b1 : B₁ * B₁ = 1)
    (h00 : Commute B₀ A₀) (h01 : Commute B₀ A₁) (h10 : Commute B₁ A₀) (h11 : Commute B₁ A₁) :
    (A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁) * (A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁)
      = 1 + 1 + 1 + 1 - (A₀ * A₁ - A₁ * A₀) * (B₀ * B₁ - B₁ * B₀) := by
  have k : ∀ a b a' b' : R, Commute b a' → a * b * (a' * b') = a * a' * (b * b') :=
    fun a b a' b' h => h.mul_mul_mul_comm a b'
  simp only [mul_add, add_mul, mul_sub, sub_mul]
  rw [k A₀ B₀ A₀ B₀ h00, k A₀ B₁ A₀ B₀ h10, k A₁ B₀ A₀ B₀ h00, k A₁ B₁ A₀ B₀ h10,
      k A₀ B₀ A₀ B₁ h00, k A₀ B₁ A₀ B₁ h10, k A₁ B₀ A₀ B₁ h00, k A₁ B₁ A₀ B₁ h10,
      k A₀ B₀ A₁ B₀ h01, k A₀ B₁ A₁ B₀ h11, k A₁ B₀ A₁ B₀ h01, k A₁ B₁ A₁ B₀ h11,
      k A₀ B₀ A₁ B₁ h01, k A₀ B₁ A₁ B₁ h11, k A₁ B₀ A₁ B₁ h01, k A₁ B₁ A₁ B₁ h11]
  simp only [a0, a1, b0, b1, one_mul, mul_one]
  abel

theorem norm_step (s : ℝ) (h : s ^ 2 ≤ 8) : s ≤ 2 * Real.sqrt 2 := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h0 := Real.sqrt_nonneg 2
  by_contra hc
  push_neg at hc
  nlinarith

theorem eigenvector :
    (!![1, 0, 0, 1; 0, -1, 1, 0; 0, 1, -1, 0; 1, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℝ).mulVec
      ![1, 0, 0, 1] = ![2, 0, 0, 2] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num

theorem max_value : Real.sqrt 2 * 2 = 2 * Real.sqrt 2 := by ring

theorem quantum_disc (a b p q : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    (a * p - b * q) ^ 2 + (a * q + b * p) ^ 2 = p ^ 2 + q ^ 2 := by
  linear_combination (p ^ 2 + q ^ 2) * h

theorem information_causality (E : ℝ) (h : 2 * E ^ 2 ≤ 1) : 4 * E ≤ 2 * Real.sqrt 2 :=
  norm_step (4 * E) (by nlinarith)

theorem game_values : (1 / 2 + 2 / 8 : ℝ) = 3 / 4 ∧
    (0.853 : ℝ) < 1 / 2 + 2 * Real.sqrt 2 / 8 ∧ 1 / 2 + 2 * Real.sqrt 2 / 8 < (0.854 : ℝ) := by
  obtain ⟨a, b⟩ := sqrt2_bounds
  refine ⟨by norm_num, ?_, ?_⟩ <;> linarith

theorem chained_three : 6 * Real.cos (Real.pi / 6) = 3 * Real.sqrt 3 ∧
    (5.19 : ℝ) < 3 * Real.sqrt 3 ∧ 3 * Real.sqrt 3 < (5.20 : ℝ) := by
  have h1 : (1.732 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 3 < (1.7321 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨by rw [Real.cos_pi_div_six]; ring, ?_, ?_⟩ <;> linarith

end WikiPhysics.TsirelsonBound
