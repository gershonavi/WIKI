import WikiPhysics.Basic

/-!
# Physics education (הוראת הפיזיקה)

* **Atwood machine.** From m₁a = m₁g − T and m₂a = T − m₂g:
  a = (m₁ − m₂)g/(m₁ + m₂) and T = 2m₁m₂g/(m₁ + m₂). With 0.55 kg and 0.45 kg, g = 9.81 m/s²:
  a = 0.981 m/s², T = 4.856 m/s²·kg, and a 1 m drop takes between 1.42 and 1.43 s.
  Inverting: g = 2h(m₁ + m₂)/((m₁ − m₂)t²).
* **Hake's normalized gain** g = (post − pre)/(100 − pre). Hake (1998), 62 courses, 6542 students:
  traditional courses ⟨g⟩ = 0.23 ± 0.04, interactive-engagement courses ⟨g⟩ = 0.48 ± 0.14
  (the ± here is the course-to-course standard deviation, not a measurement error).
  A class going from 40% to 52% (g = 0.2) lies in the traditional band and outside the
  interactive one; 40% → 70% (g = 0.5) the reverse. The two bands do not overlap.
* Duit's bibliography table sums to 2358 entries.
-/

namespace WikiPhysics.PhysicsEducation

theorem atwood (m1 m2 g a T : ℝ) (hm : m1 + m2 ≠ 0)
    (h1 : m1 * a = m1 * g - T) (h2 : m2 * a = T - m2 * g) :
    a = (m1 - m2) * g / (m1 + m2) ∧ T = 2 * m1 * m2 * g / (m1 + m2) := by
  have ha : a * (m1 + m2) = (m1 - m2) * g := by linarith
  constructor
  · rw [eq_div_iff hm]; linarith
  · rw [eq_div_iff hm]
    linear_combination (m1 + m2) * h1 - m1 * ha

theorem atwood_numbers : (0.55 - 0.45) * (9.81 : ℝ) / (0.55 + 0.45) = 0.981 ∧
    2 * 0.55 * 0.45 * (9.81 : ℝ) / (0.55 + 0.45) = 4.85595 := by norm_num

theorem atwood_drop_time : (1.42 : ℝ) < Real.sqrt (2 * 1 / 0.981) ∧ Real.sqrt (2 * 1 / 0.981) < 1.43 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Measuring g back from the timing: h = 1 m, t = 1.428 s gives g between 9.80 and 9.82 m/s². -/
theorem atwood_g_back : (9.80 : ℝ) < 2 * 1 * (0.55 + 0.45) / ((0.55 - 0.45) * 1.428 ^ 2) ∧
    2 * 1 * (0.55 + 0.45) / ((0.55 - 0.45) * 1.428 ^ 2) < (9.82 : ℝ) := by norm_num

noncomputable def gain (pre post : ℝ) : ℝ := (post - pre) / (100 - pre)

axiom gainTraditional : ℝ
axiom gainTraditional_bar : (pm 0.23 0.04).mem gainTraditional
axiom gainInteractive : ℝ
axiom gainInteractive_bar : (pm 0.48 0.14).mem gainInteractive

theorem example_traditional : gain 40 52 = 0.2 := by unfold gain; norm_num
theorem example_interactive : gain 40 70 = 0.5 := by unfold gain; norm_num

theorem traditional_class_in_traditional_band : (pm 0.23 0.04).mem (gain 40 52) := by
  rw [example_traditional]; constructor <;> norm_num

theorem traditional_class_outside_interactive_band : ¬ (pm 0.48 0.14).mem (gain 40 52) := by
  rw [example_traditional]; rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem interactive_class_in_interactive_band : (pm 0.48 0.14).mem (gain 40 70) := by
  rw [example_interactive]; constructor <;> norm_num

theorem interactive_class_outside_traditional_band : ¬ (pm 0.23 0.04).mem (gain 40 70) := by
  rw [example_interactive]; rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- The two bands are disjoint. -/
theorem bands_disjoint (x : ℝ) (h : (pm 0.23 0.04).mem x) : ¬ (pm 0.48 0.14).mem x := by
  obtain ⟨_, h2⟩ := h
  rintro ⟨l, _⟩
  have h2' : x ≤ (0.23 : ℝ) + 0.04 := h2
  have l' : (0.48 : ℝ) - 0.14 ≤ x := l
  linarith

theorem duit_total : 792 + 444 + 234 + 226 + 192 + 176 + 121 + 77 + 35 + 28 + 25 + 8 = 2358 := by norm_num

/-- Peer instruction toy model: after pair discussion the correct fraction is 1 − (1 − p)²;
    the improvement p(1 − p) is at least 0.21 whenever 0.3 ≤ p ≤ 0.7. -/
theorem peer_gain (p : ℝ) : (1 - (1 - p) ^ 2) - p = p * (1 - p) := by ring

theorem peer_gain_window (p : ℝ) (h1 : 0.3 ≤ p) (h2 : p ≤ 0.7) : 0.21 ≤ p * (1 - p) := by nlinarith

/-- Ball thrown up at 10 m/s: top after 10/9.81 s (between 1.01 and 1.02 s), height v₀²/2g between 5.09 and 5.10 m. -/
theorem ball_up : (1.01 : ℝ) < 10 / 9.81 ∧ (10 : ℝ) / 9.81 < 1.02 ∧
    (5.09 : ℝ) < 10 ^ 2 / (2 * 9.81) ∧ (10 : ℝ) ^ 2 / (2 * 9.81) < 5.10 := by norm_num

end WikiPhysics.PhysicsEducation
