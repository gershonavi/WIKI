import WikiPhysics.Basic

/-!
# Vector (molecular biology) — נשא (ביולוגיה מולקולרית)

* `library_size`: if (1 − f)^N = 1 − P then N = log(1 − P)/log(1 − f) (Clarke–Carbon); `small_library`: the case f = 1/10.
* `loss_per_generation`: with n copies sent at random to two daughters, a given daughter gets none with probability 2^(−n); the fraction of all
  cells that lack the plasmid after one division is the mean over the two daughters.
* `plasmid_mass`, `dna_share`, `ligation_mass`, `cut_sites`: worked numbers.

No experimental axiom: the inputs are sequence lengths (counts) and stated assumptions (650 g/mol per base pair, 500 copies per cell).
**Not checked:** biological claims (copy numbers, capacities, efficiencies).
-/

namespace WikiPhysics.CloningVector

noncomputable section

theorem library_size (f P : ℝ) (N : ℕ) (hf0 : 0 < f) (hf1 : f < 1) (h : (1 - f) ^ N = 1 - P) :
    (N : ℝ) = Real.log (1 - P) / Real.log (1 - f) := by
  have h1 : Real.log (1 - f) ≠ 0 := (Real.log_neg (by linarith) (by linarith)).ne
  rw [← h, Real.log_pow, mul_div_assoc, div_self h1, mul_one]

theorem small_library : (0.9 : ℚ) ^ 10 > 0.34 ∧ (0.9 : ℚ) ^ 28 > 0.05 ∧ (0.9 : ℚ) ^ 29 < 0.05 := by norm_num

/-- both daughters: one empty with probability 2^(−n) each, so the mean empty fraction is 2^(−n) -/
theorem loss_per_generation (n : ℕ) : ((1 / 2 : ℚ) ^ n + (1 / 2 : ℚ) ^ n) / 2 = (1 / 2) ^ n := by ring

theorem loss_example : (0.529 : ℚ) < (1 - (1 / 2) ^ 5) ^ 20 ∧ (1 - (1 / 2) ^ 5 : ℚ) ^ 20 < 0.531 := by norm_num

theorem plasmid_mass : |2686 * 650 / NA - (2.90e-18 : ℝ)| < 0.01e-18 := by unfold NA; rw [abs_lt]; constructor <;> norm_num

theorem dna_share : |500 * 2686 / 4.64e6 - (0.289 : ℝ)| < 0.001 := by rw [abs_lt]; constructor <;> norm_num

theorem ligation_mass : |50 * (1000 / 2686) * 3 - (55.8 : ℝ)| < 0.1 := by rw [abs_lt]; constructor <;> norm_num

theorem cut_sites : (4 : ℕ) ^ 6 = 4096 ∧ 4 ^ 8 = 65536 ∧ (11.8 : ℚ) < 48502 / 4096 ∧ (48502 / 4096 : ℚ) < 11.9 := by norm_num

end

end WikiPhysics.CloningVector
