import WikiPhysics.Basic

/-!
# Plate glass — composition, wind load on a pane, Griffith strength, reflection losses

* Experimental axiom: the certified MgO mass fraction of NIST SRM 1831 (soda-lime sheet glass),
  3.51 ± 0.05 %; MgO is what distinguishes flat glass from container glass.
* Within (honest note: a closure check with the other certified constituents of the same
  certificate, not an independent analysis): 100 − (73.08 + 13.32 + 8.20 + 1.21 + 0.33 + 0.25 +
  0.087 + 0.019) = 3.504 %.
* Excluded: zero, typical container-glass MgO (≈ 0.3 %) and 4 %.
* Calculations: maximum stress 0.2874·q·a²/t² and deflection 0.0444·q·a⁴/(E t³) of a simply
  supported 1 m square pane, 6 mm thick, under 1 kPa; Griffith fracture stress
  K_IC/(Y√(πa)) for 10 µm and 100 µm flaws (squared, to avoid roots); transmission
  (1 − R)^(2n) through one and two panes.
-/

namespace WikiPhysics.PlateGlass

axiom mgoSRM1831 : ℝ
axiom nist_srm1831_mgo : (pm 3.51 0.05).mem mgoSRM1831

theorem by_difference_within_error_bar :
    (pm 3.51 0.05).mem ((100 : ℝ) - (73.08 + 13.32 + 8.20 + 1.21 + 0.33 + 0.25 + 0.087 + 0.019)) := by
  unfold pm Bar.mem; constructor <;> norm_num

theorem zero_excluded : ¬ (pm 3.51 0.05).mem (0 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem container_mgo_excluded : ¬ (pm 3.51 0.05).mem (0.3 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem four_percent_excluded : ¬ (pm 3.51 0.05).mem (4 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

/-- 1 m square pane, 6 mm, 1 kPa: stress ≈ 7.98 MPa, deflection ≈ 2.94 mm. -/
theorem wind_load :
    (7.98 : ℝ) < 0.2874 * 1000 / 0.006 ^ 2 / 1e6 ∧ (0.2874 : ℝ) * 1000 / 0.006 ^ 2 / 1e6 < 7.99 ∧
      (2.93 : ℝ) < 0.0444 * 1000 / (70e9 * 0.006 ^ 3) * 1e3 ∧
      (0.0444 : ℝ) * 1000 / (70e9 * 0.006 ^ 3) * 1e3 < 2.94 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Griffith, squared: σ² = K²/(Y² π a). With π ∈ (3.14, 3.15), K = 0.75 MPa√m, Y = 1.12:
a 10 µm flaw gives σ between 119 and 120 MPa, a 100 µm flaw between 37 and 38 MPa. -/
theorem griffith (p : ℝ) (hp : 3.14 < p ∧ p < 3.15) :
    (119 : ℝ) ^ 2 < 0.75 ^ 2 / (1.12 ^ 2 * p * 1e-5) ∧ 0.75 ^ 2 / (1.12 ^ 2 * p * 1e-5) < (120 : ℝ) ^ 2 ∧
      (37 : ℝ) ^ 2 < 0.75 ^ 2 / (1.12 ^ 2 * p * 1e-4) ∧ 0.75 ^ 2 / (1.12 ^ 2 * p * 1e-4) < (38 : ℝ) ^ 2 := by
  obtain ⟨h1, h2⟩ := hp
  have q1 : (0 : ℝ) < 1.12 ^ 2 * p * 1e-5 := by positivity
  have q2 : (0 : ℝ) < 1.12 ^ 2 * p * 1e-4 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ q1]; nlinarith
  · rw [div_lt_iff₀ q1]; nlinarith
  · rw [lt_div_iff₀ q2]; nlinarith
  · rw [div_lt_iff₀ q2]; nlinarith

/-- Reflection losses: one pane (two surfaces) and two panes with R = ((1.52 − 1)/2.52)². -/
theorem reflection_losses :
    (0.916 : ℝ) < (1 - ((1.52 - 1) / 2.52) ^ 2) ^ 2 ∧ (1 - ((1.52 - 1) / 2.52 : ℝ) ^ 2) ^ 2 < 0.917 ∧
      (0.840 : ℝ) < (1 - ((1.52 - 1) / 2.52) ^ 2) ^ 4 ∧ (1 - ((1.52 - 1) / 2.52 : ℝ) ^ 2) ^ 4 < 0.841 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end WikiPhysics.PlateGlass
