import Mathlib

/-!
# ChIP-seq

* `motif_hits`: a 10-letter word occurs about 5150 times by chance on two strands of 2.7e9 positions.
* `background`: λ = N w / G = 20/27 and 13.5 million windows.
* `two_hills`: x − d/2 and x + d/2 are d apart and their mean is x.
* `tail`: P(X ≥ k) = 1 − Σ_{i<k} e^{−λ} λ^i/i!; `tail_bound`: a bound on the remainder of the exponential series bounds it;
  `ten_reads`: with λ = 20/27 fewer than 0.3 windows with at least 10 reads are expected (the article's 0.09 is a numerical value).
* `complexity`: C(1 − e^{−N/C}) is at most N and at most C; `enrichment`, `normalised`: worked numbers.

No experimental axiom: read numbers and genome sizes are typical inputs, not measurements.
**Not checked:** that real background is Poisson (it is not uniform), the biological statements.
-/

namespace WikiPhysics.ChIPSeq

noncomputable section

open Finset

theorem motif_hits : (4 : ℕ) ^ 10 = 1048576 ∧ |2 * 2.7e9 / 1048576 - (5150 : ℝ)| < 1 := by
  constructor
  · norm_num
  · rw [abs_lt]; constructor <;> norm_num

theorem background : (1e7 : ℚ) * 200 / 2.7e9 = 20 / 27 ∧ (2.7e9 : ℚ) / 200 = 1.35e7 := by norm_num

theorem two_hills (x d : ℝ) : (x + d / 2) - (x - d / 2) = d ∧ ((x + d / 2) + (x - d / 2)) / 2 = x := by
  constructor <;> ring

/-- P(X = i) -/
def pois (l : ℝ) (i : ℕ) : ℝ := Real.exp (-l) * (l ^ i / (i.factorial : ℝ))

/-- P(X ≥ k) -/
def tail (l : ℝ) (k : ℕ) : ℝ := 1 - ∑ i ∈ range k, pois l i

/-- an upper bound on the remainder of the exponential series bounds the Poisson tail -/
theorem tail_bound (l B : ℝ) (k : ℕ) (hl : 0 ≤ l) (hB0 : 0 ≤ B)
    (hB : Real.exp l ≤ ∑ i ∈ range k, l ^ i / (i.factorial : ℝ) + B) : tail l k ≤ B := by
  have hs : ∑ i ∈ range k, pois l i = Real.exp (-l) * ∑ i ∈ range k, l ^ i / (i.factorial : ℝ) := by
    rw [mul_sum]; rfl
  have h1 : Real.exp (-l) * Real.exp l = 1 := by rw [← Real.exp_add]; simp
  have h2 : 0 < Real.exp (-l) := Real.exp_pos _
  have h3 : Real.exp (-l) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h4 : Real.exp (-l) * Real.exp l ≤ Real.exp (-l) * (∑ i ∈ range k, l ^ i / (i.factorial : ℝ)) + Real.exp (-l) * B := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left hB h2.le
  have h5 : Real.exp (-l) * B ≤ 1 * B := mul_le_mul_of_nonneg_right h3 hB0
  unfold tail
  rw [hs]; linarith

theorem ten_reads : 1.35e7 * tail (20 / 27) 10 < 0.3 := by
  have h := Real.exp_bound' (x := 20 / 27) (by norm_num) (by norm_num) (n := 10) (by norm_num)
  have hb : tail (20 / 27) 10 ≤ (20 / 27) ^ 10 * ((10 : ℕ) + 1) / ((Nat.factorial 10 : ℕ) * (10 : ℕ)) :=
    tail_bound _ _ _ (by norm_num) (by positivity) h
  have hn : (1.35e7 : ℝ) * ((20 / 27) ^ 10 * ((10 : ℕ) + 1) / ((Nat.factorial 10 : ℕ) * (10 : ℕ))) < 0.3 := by
    norm_num [Nat.factorial]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb (by norm_num)) hn

theorem complexity (C N : ℝ) (hC : 0 < C) :
    C * (1 - Real.exp (-(N / C))) ≤ N ∧ C * (1 - Real.exp (-(N / C))) ≤ C := by
  have h1 := Real.add_one_le_exp (-(N / C))
  have h2 := Real.exp_pos (-(N / C))
  have h3 : C * (N / C) = N := by field_simp
  constructor <;> nlinarith

theorem enrichment : (0.05 * 1e7 : ℚ) / (20000 * 300) = 1 / 12 ∧ (23 : ℚ) < 1 / 12 / (0.95 * 1e7 / 2.7e9) ∧
    1 / 12 / (0.95 * 1e7 / 2.7e9) < (24 : ℚ) := by norm_num

theorem normalised : (300 : ℚ) / 10 = 30 ∧ (450 : ℚ) / 20 = 22.5 := by norm_num

end

end WikiPhysics.ChIPSeq
