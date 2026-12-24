import WikiPhysics.Basic

/-!
# The paper-folding limit — Gallivan's loss formula

* Axiom (typical 80 g/m² copy paper; the bar is ours): sheet thickness t = 0.100 ± 0.005 mm.
* Theory (Gallivan 2002): folding a strip in one direction n times consumes in the curved folds
  L(n) = (π t / 6)(2ⁿ + 4)(2ⁿ − 1). Algebra proved below: with x = 2ⁿ,
  (x + 4)(x − 1) = x² + 3x − 4, and the increment L(n+1) − L(n) = π t · x(x + 1)/2, the sum of
  the half-circles π t j (j = 1 … x) of the x layers bent in fold n + 1.
* Propagated: L(7) ∈ [833, 922] mm. Propagation of our bar only.
* Exclusion: a square sheet of side W can take n folds in alternate directions only if
  W ≥ π t 2^{3(n−1)/2}; for n = 8 this needs W² ≥ π² t² 2²¹ > 297² mm², so an A4 sheet
  (297 mm long side) cannot be folded 8 times — consistent with the "seven folds" rule.
-/

namespace WikiPhysics.PaperFolding

def thickness : Bar := ⟨0.100 - 0.005, 0.100 + 0.005⟩

axiom t : ℝ
axiom t_measured : thickness.mem t

noncomputable def stripLength (t x : ℝ) : ℝ := Real.pi * t / 6 * ((x + 4) * (x - 1))

theorem factor (x : ℝ) : (x + 4) * (x - 1) = x ^ 2 + 3 * x - 4 := by ring

theorem increment (t x : ℝ) :
    stripLength t (2 * x) - stripLength t x = Real.pi * t * (x * (x + 1) / 2) := by
  unfold stripLength; ring

theorem seven_folds_within (s : ℝ) (hs : thickness.mem s) :
    (833 : ℝ) ≤ stripLength s 128 ∧ stripLength s 128 ≤ (922 : ℝ) := by
  obtain ⟨h1, h2⟩ := hs
  have h1' : (0.100 - 0.005 : ℝ) ≤ s := h1
  have h2' : s ≤ (0.100 + 0.005 : ℝ) := h2
  have hp1 := Real.pi_gt_d4
  have hp2 := Real.pi_lt_d4
  unfold stripLength
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1' Real.pi_pos.le,
    mul_le_mul_of_nonneg_left h2' Real.pi_pos.le]

theorem a4_eight_folds_excluded (s : ℝ) (hs : thickness.mem s) :
    (297 : ℝ) ^ 2 < Real.pi ^ 2 * s ^ 2 * 2 ^ 21 := by
  obtain ⟨h1, _⟩ := hs
  have h1' : (0.100 - 0.005 : ℝ) ≤ s := h1
  have hp1 := Real.pi_gt_d4
  have hs2 : (0.095 : ℝ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have hpp : (3.1415 : ℝ) ^ 2 ≤ Real.pi ^ 2 := pow_le_pow_left₀ (by norm_num) hp1.le 2
  have hprod : (3.1415 : ℝ) ^ 2 * 0.095 ^ 2 ≤ Real.pi ^ 2 * s ^ 2 :=
    mul_le_mul hpp hs2 (by norm_num) (by positivity)
  nlinarith

end WikiPhysics.PaperFolding
