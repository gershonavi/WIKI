import WikiPhysics.Basic

/-!
# Artur Ekert — the CHSH test behind E91

* Experimental axiom: CHSH value measured by Aspect, Grangier & Roger, Phys. Rev. Lett. 49, 91 (1982):
  S = 2.697 ± 0.015.
* Theory: quantum mechanics with the measured polarizer efficiencies predicts 2.70 ± 0.05; we take the
  central value 2.70 — inside.
* Excluded: local hidden variables (S ≤ 2), the ideal Tsirelson value 2√2 (the real polarizers are imperfect),
  and the intercept–resend eavesdropper (√2).
* Worked identities: the local bound |x(y − y') + x'(y + y')| = 2 for ±1 values, the optimal-angle sum
  3 cos 45° − cos 135° = 2√2.
-/

namespace WikiPhysics.ArturEkert

axiom S : ℝ
axiom S_measured : (pm 2.697 0.015).mem S

theorem qm_within_error_bar : (pm 2.697 0.015).mem 2.70 := by constructor <;> norm_num

theorem local_hidden_variables_excluded (s : ℝ) (hs : s ≤ 2) : ¬ (pm 2.697 0.015).mem s := by
  rintro ⟨h1, _⟩; change (2.697:ℝ) - 0.015 ≤ s at h1; linarith

theorem tsirelson_ideal_excluded : ¬ (pm 2.697 0.015).mem (2 * Real.sqrt 2) := by
  rintro ⟨h1, h2⟩
  change (2.697:ℝ) - 0.015 ≤ _ at h1; change _ ≤ (2.697:ℝ) + 0.015 at h2
  have : (1.414:ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith

theorem eavesdropper_excluded : ¬ (pm 2.697 0.015).mem (Real.sqrt 2) := by
  rintro ⟨h1, _⟩
  change (2.697:ℝ) - 0.015 ≤ _ at h1
  have : Real.sqrt 2 < 1.5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  linarith

/-- Local bound: for x, x', y, y' ∈ {±1}, x(y − y') + x'(y + y') = ±2. -/
theorem local_bound (x x' y y' : ℝ) (hx : x = 1 ∨ x = -1) (hx' : x' = 1 ∨ x' = -1)
    (hy : y = 1 ∨ y = -1) (hy' : y' = 1 ∨ y' = -1) :
    |x * (y - y') + x' * (y + y')| = 2 := by
  rcases hx with rfl | rfl <;> rcases hx' with rfl | rfl <;> rcases hy with rfl | rfl <;>
    rcases hy' with rfl | rfl <;> norm_num

/-- Optimal angles: 3 cos 45° − cos 135° = 4/√2 = 2√2 (with cos 45° = √2/2, cos 135° = −√2/2). -/
theorem tsirelson : 3 * (Real.sqrt 2 / 2) - (-(Real.sqrt 2 / 2)) = 2 * Real.sqrt 2 := by ring

theorem aspect_sigmas : (46 : ℝ) < (2.697 - 2) / 0.015 := by norm_num

end WikiPhysics.ArturEkert
