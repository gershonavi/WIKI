import Mathlib

/-!
# Sequence logo — לוגו רצף

* `nonneg_term`, `information_nonneg`: Σ f ln(s f) ≥ 0 for positive frequencies that sum to 1 (stated for four letters).
* `example1`: H = 1.75 for (1/2, 1/4, 1/8, 1/8), using log₂ of powers of two.
* `mean_score`: Σ f log₂(4f) = 2 − H.
* `counts`: the letter counts of the ten sites at positions 1, 2 and 6.
* `bias_sum`: Σ(1 − f_b) = s − 1; `correction`: 3/(20 ln 2) lies between 0.216 and 0.217.
* `required_bits`: 2^12 < 4600 < 2^13.

No experimental axiom: the ten sequences are invented and the rest is mathematics.
**Not checked:** the second-order expansion behind the small-sample correction, the biological statements.
-/

namespace WikiPhysics.SequenceLogo

noncomputable section

theorem nonneg_term (f s : ℝ) (hf : 0 < f) (hs : 0 < s) : f - 1 / s ≤ f * Real.log (s * f) := by
  have hx : 0 < s * f := by positivity
  have h := Real.one_sub_inv_le_log_of_pos hx
  have h2 : f * (1 - (s * f)⁻¹) ≤ f * Real.log (s * f) := mul_le_mul_of_nonneg_left h hf.le
  have h3 : f * (1 - (s * f)⁻¹) = f - 1 / s := by
    first | (field_simp; done) | (field_simp; ring)
  linarith

theorem information_nonneg (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (h : a + b + c + d = 1) :
    0 ≤ a * Real.log (4 * a) + b * Real.log (4 * b) + c * Real.log (4 * c) + d * Real.log (4 * d) := by
  have h1 := nonneg_term a 4 ha (by norm_num)
  have h2 := nonneg_term b 4 hb (by norm_num)
  have h3 := nonneg_term c 4 hc (by norm_num)
  have h4 := nonneg_term d 4 hd (by norm_num)
  linarith

theorem log2_pow (n : ℕ) : Real.logb 2 (1 / 2 ^ n) = -n := by
  rw [one_div, Real.logb_inv, ← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]

theorem example1 : -(1 / 2 * Real.logb 2 (1 / 2 ^ 1) + 1 / 4 * Real.logb 2 (1 / 2 ^ 2) + 1 / 8 * Real.logb 2 (1 / 2 ^ 3)
    + 1 / 8 * Real.logb 2 (1 / 2 ^ 3)) = 1.75 := by
  rw [log2_pow, log2_pow, log2_pow]; norm_num

theorem mean_score (f : ℝ) (hf : 0 < f) : f * Real.logb 2 (4 * f) = 2 * f + f * Real.logb 2 f := by
  have h4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
  rw [Real.logb_mul (by norm_num) hf.ne', h4]; ring

def sites : List String :=
  ["TATAAT", "TATGAT", "TACAAT", "GATAAT", "TATATT", "TATAAT", "TAAAAT", "TTTAAT", "TATACT", "CATAAT"]

def count (j : ℕ) (x : Char) : ℕ := (sites.filter (fun s => s.toList[j]? = some x)).length

theorem counts : count 0 'T' = 8 ∧ count 0 'C' = 1 ∧ count 0 'G' = 1 ∧ count 1 'A' = 9 ∧ count 5 'T' = 10 := by decide +kernel

theorem bias_sum (a b c d : ℝ) (h : a + b + c + d = 1) : (1 - a) + (1 - b) + (1 - c) + (1 - d) = 3 := by linarith

theorem correction : 0.216 < 3 / (20 * Real.log 2) ∧ 3 / (20 * Real.log 2) < 0.217 := by
  have a := Real.log_two_gt_d9
  have b := Real.log_two_lt_d9
  constructor
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

theorem required_bits : (2 : ℕ) ^ 12 < 9200000 / 2000 ∧ 9200000 / 2000 < 2 ^ 13 := by norm_num

end

end WikiPhysics.SequenceLogo
