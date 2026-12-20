import WikiPhysics.Basic

/-!
# History of optics — Fresnel's drag coefficient

* Experimental axiom: drag coefficient of light in moving water, 0.434 ± 0.02
  (Michelson & Morley 1886, repeating Fizeau's 1851 experiment).
* Theory: Fresnel (1818), and later relativistic velocity addition, f = 1 − 1/n² with n = 1.333.
* Excluded: full drag of the aether (f = 1) and a perfectly stationary aether (f = 0).
* Worked numbers: Descartes' rainbow condition cos²θ = (n² − 1)/3, Snell's law at 45°.
-/

namespace WikiPhysics.HistoryOfOptics

axiom drag : ℝ
axiom drag_measured : (pm 0.434 0.02).mem drag

noncomputable def fresnel (n : ℝ) : ℝ := 1 - 1 / n ^ 2

theorem fresnel_within_error_bar : (pm 0.434 0.02).mem (fresnel 1.333) := by
  unfold fresnel; constructor <;> norm_num

theorem full_drag_excluded : ¬ (pm 0.434 0.02).mem (1 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

theorem no_drag_excluded : ¬ (pm 0.434 0.02).mem (0 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

/-- Fresnel's value for water lies between 0.437 and 0.438. -/
theorem fresnel_water : 0.437 < fresnel 1.333 ∧ fresnel 1.333 < 0.438 := by
  unfold fresnel; constructor <;> norm_num

/-- Relativistic velocity addition reproduces Fresnel to first order: the exact relativistic value
(c/n + v)/(1 + v/(n c)) differs from c/n + v(1 − 1/n²) by v²(n²−1)/(n²(nc + v)) · ... ; here we prove the
identity (c/n + v) − (c/n + v(1 − 1/n²))(1 + v/(nc)) = −v²(1 − 1/n²)/(n c). -/
theorem relativistic_first_order (c n v : ℝ) (hc : c ≠ 0) (hn : n ≠ 0) :
    (c / n + v) - (c / n + v * (1 - 1 / n ^ 2)) * (1 + v / (n * c)) = -(v ^ 2 * (1 - 1 / n ^ 2)) / (n * c) := by
  field_simp
  try ring

/-- Descartes' rainbow condition for n = 1.333: cos²θ = (n² − 1)/3 lies between 0.2589 and 0.2590. -/
theorem rainbow_condition : (0.2589 : ℝ) < (1.333 ^ 2 - 1) / 3 ∧ ((1.333 : ℝ) ^ 2 - 1) / 3 < 0.2590 := by
  constructor <;> norm_num

/-- Snell at 45°: sin θ₂ = (√2/2)/1.333 lies between 0.5304 and 0.5306. -/
theorem snell_45 : (0.5304 : ℝ) < Real.sqrt 2 / 2 / 1.333 ∧ Real.sqrt 2 / 2 / 1.333 < 0.5306 := by
  have s1 : (1.41421 : ℝ) < Real.sqrt 2 := by apply Real.lt_sqrt_of_sq_lt; norm_num
  have s2 : Real.sqrt 2 < (1.41422 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

end WikiPhysics.HistoryOfOptics
