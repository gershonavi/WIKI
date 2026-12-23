import WikiPhysics.Basic

/-!
# Absolute rotation — clocks flown around the rotating Earth, and the rotating bucket

* Experimental axiom: Hafele–Keating (1971–72), westward circumnavigation, measured clock gain
  relative to the ground clocks Δt_W = (273 ± 7) ns.
* Within: the predicted westward effect is the gravitational term (+179 ns) plus the kinematic
  term (+96 ns) computed in the non-rotating Earth-centred frame: 275 ns, inside the bar.
* Excluded: the gravitational term alone (179 ns), and the prediction that treats the rotating
  Earth's surface as inertial, which replaces the kinematic term by the direction-independent part
  (96 + (−184))/2 = −44 ns, giving 135 ns. The east–west asymmetry (the Sagnac part,
  (96 − (−184))/2 = 140 ns per direction) is the measurable sign of absolute rotation.
* Honest note: the eastward prediction (−40 ns) lies outside the eastward measured bar
  (−59 ± 10 ns); only the combined uncertainties (± 23 ns on the prediction) overlap. This is
  recorded as a theorem rather than hidden.
* Calculations: the rotating-bucket paraboloid z = Ω²r²/(2g) for 2 rev/s at r = 0.1 m
  (π as a hypothesis) gives a rise of about 8.05 cm.
-/

namespace WikiPhysics.AbsoluteRotation

axiom westward : ℝ
axiom hafele_keating_west : (pm 273 7).mem westward

theorem westward_within_error_bar : (pm 273 7).mem ((179 : ℝ) + 96) := by
  unfold pm Bar.mem; norm_num

theorem gravity_only_excluded : ¬ (pm 273 7).mem (179 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

/-- Direction-independent kinematic part and Sagnac part from the two kinematic predictions. -/
theorem kinematic_split : ((96 : ℝ) + (-184)) / 2 = -44 ∧ ((96 : ℝ) - (-184)) / 2 = 140 := by
  constructor <;> norm_num

theorem nonrotating_earth_excluded : ¬ (pm 273 7).mem ((179 : ℝ) + (-44)) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

/-- Transparency: the eastward prediction −40 ns is outside the eastward measured bar −59 ± 10 ns,
but the prediction's own bar (± 23 ns) overlaps it. -/
theorem eastward_tension : ¬ (pm (-59) 10).mem (-40 : ℝ) ∧ (-40 : ℝ) - 23 ≤ -59 + 10 := by
  constructor
  · unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h
  · norm_num

/-- Rotating bucket: z = Ω²r²/(2g) with Ω = 2π·2 s⁻¹, r = 0.1 m, g = 9.80665 m/s². -/
theorem bucket_rise (p : ℝ) (hp : 3.14159 < p ∧ p < 3.1416) :
    0.0804 ≤ (4 * p) ^ 2 * 0.1 ^ 2 / (2 * 9.80665) ∧ (4 * p) ^ 2 * 0.1 ^ 2 / (2 * 9.80665) ≤ 0.0806 := by
  obtain ⟨h1, h2⟩ := hp
  constructor
  · rw [le_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_le_iff₀ (by norm_num)]; nlinarith

end WikiPhysics.AbsoluteRotation
