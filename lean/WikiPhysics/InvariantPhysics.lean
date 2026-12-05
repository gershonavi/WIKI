import WikiPhysics.Basic

/-!
# Invariant (physics)

Checks for the Hebrew article "שמורה (פיזיקה)":

* the Lorentz boost (`γ²(1 − β²) = 1`) keeps the interval `(ct)² − x²` and the mass shell `E² − (pc)²`;
* the field invariants `E·B` and `E² − c²B²` (units c = 1) are unchanged by a boost along x;
* a Galilean boost `x ↦ x − vt` leaves time differences and the second difference
  (acceleration) unchanged, but not velocities;
* energy is conserved but not invariant: it changes under a boost (`E' = γ(E − βpc)`);
* Michelson–Morley (1887): an ether at 30 km/s would shift the fringes by `2Lv²/(λc²)` ≥ 0.37 for
  L = 11 m, λ = 590 nm; the observed shift was below 0.02. The invariant speed of light predicts 0, inside
  the bar; the ether prediction lies outside it.
-/

namespace WikiPhysics.InvariantPhysics

theorem interval (γ β ct x : ℝ) (hγ : γ ^ 2 * (1 - β ^ 2) = 1) :
    (γ * (ct - β * x)) ^ 2 - (γ * (x - β * ct)) ^ 2 = ct ^ 2 - x ^ 2 := by
  linear_combination (ct ^ 2 - x ^ 2) * hγ

theorem mass_shell (γ β E pc : ℝ) (hγ : γ ^ 2 * (1 - β ^ 2) = 1) :
    (γ * (E - β * pc)) ^ 2 - (γ * (pc - β * E)) ^ 2 = E ^ 2 - pc ^ 2 :=
  interval γ β E pc hγ

/-- Energy is conserved, not invariant: a particle at rest (p = 0) has `E' = γE ≠ E` when `γ ≠ 1`. -/
theorem energy_not_invariant (γ β E : ℝ) (hγ : γ ≠ 1) (hE : E ≠ 0) : γ * (E - β * 0) ≠ E := by
  intro h
  rw [mul_zero, sub_zero] at h
  have h2 : (γ - 1) * E = 0 := by linear_combination h
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact hγ (by linarith)
  · exact hE h3

theorem field_dot (γ v Ex Ey Ez Bx By Bz : ℝ) (hγ : γ ^ 2 * (1 - v ^ 2) = 1) :
    Ex * Bx + (γ * (Ey - v * Bz)) * (γ * (By + v * Ez)) + (γ * (Ez + v * By)) * (γ * (Bz - v * Ey)) =
      Ex * Bx + Ey * By + Ez * Bz := by
  linear_combination (Ey * By + Ez * Bz) * hγ

theorem field_square (γ v Ex Ey Ez Bx By Bz : ℝ) (hγ : γ ^ 2 * (1 - v ^ 2) = 1) :
    (Ex ^ 2 + (γ * (Ey - v * Bz)) ^ 2 + (γ * (Ez + v * By)) ^ 2) -
        (Bx ^ 2 + (γ * (By + v * Ez)) ^ 2 + (γ * (Bz - v * Ey)) ^ 2) =
      (Ex ^ 2 + Ey ^ 2 + Ez ^ 2) - (Bx ^ 2 + By ^ 2 + Bz ^ 2) := by
  linear_combination (Ey ^ 2 + Ez ^ 2 - By ^ 2 - Bz ^ 2) * hγ

/-- Galilean boost: the second difference of positions (acceleration) is unchanged. -/
theorem galilean_acceleration (x : ℝ → ℝ) (v t dt : ℝ) :
    ((x (t + dt) - v * (t + dt)) - 2 * (x t - v * t) + (x (t - dt) - v * (t - dt))) =
      x (t + dt) - 2 * x t + x (t - dt) := by
  ring

/-- ...but the first difference (velocity) changes by `v dt`. -/
theorem galilean_velocity (x : ℝ → ℝ) (v t dt : ℝ) :
    (x (t + dt) - v * (t + dt)) - (x t - v * t) = (x (t + dt) - x t) - v * dt := by
  ring

/-- Expected Michelson–Morley shift with an ether: `2 L v² / (λ c²)`. -/
noncomputable def etherShift (L v lam : ℝ) : ℝ := 2 * L * v ^ 2 / (lam * c ^ 2)

theorem ether_shift_value : 0.37 < etherShift 11 30000 5.9e-7 ∧ etherShift 11 30000 5.9e-7 < 0.38 := by
  unfold etherShift; simp only [c]; constructor <;> norm_num

/-- Michelson and Morley (1887): the shift was less than one twentieth of 0.4 fringe. -/
axiom mmShift : ℝ
axiom mmShift_bar : (pm 0 0.02).mem mmShift

/-- The invariant speed of light predicts no shift: inside the bar. -/
theorem invariant_c_within_error_bar : (pm 0 0.02).mem 0 := by
  simp only [pm, Bar.mem]; constructor <;> norm_num

/-- The ether prediction is outside the bar. -/
theorem ether_excluded : ¬ (pm 0 0.02).mem (etherShift 11 30000 5.9e-7) := by
  intro h
  have := ether_shift_value.1
  simp only [pm, Bar.mem] at h
  linarith [h.2]

end WikiPhysics.InvariantPhysics
