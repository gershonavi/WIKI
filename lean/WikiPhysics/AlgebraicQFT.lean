import WikiPhysics.Basic

/-!
# Algebraic quantum field theory — locality and the Bell–CHSH bound

* Experimental axiom: loophole-free Bell test, Hensen et al., Nature 526, 682 (2015):
  CHSH value S = 2.42 ± 0.20.
* Excluded: any local-realistic (classical) model, which obeys |S| ≤ 2 (proved below for
  numbers of modulus at most 1), lies outside the bar.
* Consistent: the whole bar lies below Tsirelson's quantum bound 2√2 ≈ 2.828, which the vacuum
  state of a free AQFT net attains for suitable spacelike-separated regions (Summers–Werner).
  This is a consistency statement: the experiment does not reach the maximum.
* Theory (algebra): if commuting ±1-valued observables are replaced by real numbers a, a′, b, b′
  with |·| ≤ 1, then |a(b + b′) + a′(b − b′)| ≤ 2.
-/

namespace WikiPhysics.AlgebraicQFT

def hensen : Bar := ⟨2.42 - 0.20, 2.42 + 0.20⟩

axiom chsh : ℝ
axiom chsh_measured : hensen.mem chsh

/-- The classical CHSH inequality. -/
theorem chsh_classical (a a' b b' : ℝ) (ha : |a| ≤ 1) (ha' : |a'| ≤ 1)
    (hb : |b| ≤ 1) (hb' : |b'| ≤ 1) :
    |a * (b + b') + a' * (b - b')| ≤ 2 := by
  have h1 : |a * (b + b')| ≤ |b + b'| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ha
  have h2 : |a' * (b - b')| ≤ |b - b'| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ha'
  have h3 : |b + b'| + |b - b'| ≤ 2 := by
    rcases abs_le.mp hb with ⟨hb1, hb2⟩
    rcases abs_le.mp hb' with ⟨hb1', hb2'⟩
    rcases le_total 0 (b + b') with h | h <;> rcases le_total 0 (b - b') with h' | h' <;>
      simp only [abs_of_nonneg, abs_of_nonpos, h, h'] <;> linarith
  calc |a * (b + b') + a' * (b - b')| ≤ |a * (b + b')| + |a' * (b - b')| := abs_add_le _ _
    _ ≤ 2 := by linarith

theorem local_realism_excluded (S : ℝ) (hS : S ≤ 2) : ¬ hensen.mem S := by
  rintro ⟨h, _⟩
  have h' : (2.42 - 0.20 : ℝ) ≤ S := h
  linarith

theorem measured_violates_classical : 2 < chsh := by
  obtain ⟨h, _⟩ := chsh_measured
  have h' : (2.42 - 0.20 : ℝ) ≤ chsh := h
  linarith

theorem bar_below_tsirelson : (2.42 + 0.20 : ℝ) < 2 * Real.sqrt 2 := by
  have : (1.414 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  linarith

theorem measured_below_tsirelson : chsh < 2 * Real.sqrt 2 := by
  obtain ⟨_, h⟩ := chsh_measured
  have h' : chsh ≤ (2.42 + 0.20 : ℝ) := h
  linarith [bar_below_tsirelson]

end WikiPhysics.AlgebraicQFT
