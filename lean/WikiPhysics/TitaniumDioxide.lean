import WikiPhysics.Basic

/-!
# Titanium dioxide — טיטניום דו-חמצני

* Experimental axiom: the density of rutile, 4.25 g/cm³ with a bar of 0.03 that is OURS (handbooks give 4.23 to 4.27).
  `rutile_within_error_bar`: the unit cell (4.594, 4.594, 2.959 Å, Z = 2) gives a value inside.
* `anatase`, `chalk`, `rutile_reflection`, `ratio`, `opacity`, `gap_anatase`, `gap_rutile`, `mirror`, `water`,
  `ilmenite`: worked numbers from rounded literature inputs.
-/

namespace WikiPhysics.TitaniumDioxide

noncomputable section

/-- Measured density of rutile, g/cm³. -/
axiom rhoRutile : ℝ
/-- 4.25 ± 0.03 (our bar). -/
axiom rhoRutile_bar : 4.22 ≤ rhoRutile ∧ rhoRutile ≤ 4.28

def cell (Z a b : ℝ) : ℝ := Z * 79.866 / NA / (a ^ 2 * b * 1e-24)

theorem rutile_within_error_bar : 4.22 ≤ cell 2 4.594 2.959 ∧ cell 2 4.594 2.959 ≤ 4.28 ∧
    |cell 2 4.594 2.959 - rhoRutile| ≤ 0.06 := by
  obtain ⟨h1, h2⟩ := rhoRutile_bar
  have a : (4.22 : ℝ) ≤ cell 2 4.594 2.959 := by unfold cell NA; norm_num
  have b : cell 2 4.594 2.959 ≤ (4.28 : ℝ) := by unfold cell NA; norm_num
  refine ⟨a, b, ?_⟩
  rw [abs_le]; constructor <;> linarith

theorem anatase : (3.88 : ℝ) < cell 4 3.785 9.514 ∧ cell 4 3.785 9.514 < (3.90 : ℝ) := by
  unfold cell NA; constructor <;> norm_num

def Rf (n m : ℝ) : ℝ := ((n - m) / (n + m)) ^ 2

theorem chalk : (0.00104 : ℝ) < Rf 1.6 1.5 ∧ Rf 1.6 1.5 < (0.00105 : ℝ) := by unfold Rf; constructor <;> norm_num
theorem rutile_reflection : (0.0719 : ℝ) < Rf 2.6 1.5 ∧ Rf 2.6 1.5 < (0.072 : ℝ) := by
  unfold Rf; constructor <;> norm_num
theorem ratio : (68 : ℝ) < Rf 2.6 1.5 / Rf 1.6 1.5 ∧ Rf 2.6 1.5 / Rf 1.6 1.5 < (70 : ℝ) := by
  unfold Rf; constructor <;> norm_num

theorem opacity : (0.10 : ℝ) < 0.928 ^ 30 ∧ (0.928 : ℝ) ^ 30 < 0.11 ∧ (0.96 : ℝ) < 0.999 ^ 30 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem gap_anatase : (387e-9 : ℝ) < h * c / (3.2 * e) ∧ h * c / (3.2 * e) < (388e-9 : ℝ) := by
  unfold h c e; constructor <;> norm_num
theorem gap_rutile : (413e-9 : ℝ) < h * c / (3.0 * e) ∧ h * c / (3.0 * e) < (414e-9 : ℝ) := by
  unfold h c e; constructor <;> norm_num

def Y : ℝ := (2.4 / 1.46) ^ 14 * 2.4 ^ 2 / 1.52

theorem mirror : (0.9989 : ℝ) < ((1 - Y) / (1 + Y)) ^ 2 ∧ ((1 - Y) / (1 + Y)) ^ 2 < (0.9991 : ℝ) := by
  unfold Y; constructor <;> norm_num

theorem water : (0.019 : ℝ) < 0.05 * (1.23 / 3.2) ∧ 0.05 * (1.23 / 3.2) < (0.02 : ℝ) := by constructor <;> norm_num

theorem ilmenite : (0.526 : ℝ) < 79.87 / 151.7 ∧ 79.87 / 151.7 < (0.527 : ℝ) ∧ (1 : ℝ) < 151.9 / 151.7 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

end

end WikiPhysics.TitaniumDioxide
