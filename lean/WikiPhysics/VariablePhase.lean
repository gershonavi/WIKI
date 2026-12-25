import WikiPhysics.Basic

/-!
# Variable phase method (שיטת פונקציות הפאזה)

**No experimental axiom**: this is a computational method of scattering theory;
the checks are of the derivation (the worked numbers are compared with the exact
square-well solution in the article, by numerical integration).

Checks (with `s = sin φ`, `c = cos φ`, `φ = kr + δ`, `s² + c² = 1`):
* `phase_equation`: from the gauge condition `A′s + Aδ′c = 0` and the Schrödinger
  equation `kA′c − kAδ′s = UAs`, it follows that `δ′ = −(U/k) s²` (for `A, k ≠ 0`);
* `amplitude_equation`: and `A′ = (U/k) A s c`;
* `born_first_iteration`: with `δ ≈ 0` inside the sine, the integrand is
  `−(U/k) sin²(kr)` (definitional check of the first iterate);
* `scattering_length_equation`: substituting `δ = −k a`, `sin² ≈ k²(r − a)²` gives
  `a′ = U (r − a)²`;
* `critical_depth`: the first bound state of a square well of radius 1 appears
  at `K₀ = π/2`, i.e. `U₀ = π²/4`, between 2.467 and 2.468.
-/

namespace WikiPhysics.VariablePhase

open WikiPhysics

theorem phase_equation (A A' d U k s c : ℝ) (hA : A ≠ 0) (hk : k ≠ 0)
    (hs : s ^ 2 + c ^ 2 = 1)
    (h1 : A' * s + A * d * c = 0) (h2 : k * A' * c - k * A * d * s = U * A * s) :
    d = -(U / k) * s ^ 2 := by
  have h3 : k * A * d = -(U * A * s ^ 2) := by
    linear_combination (k * c) * h1 - s * h2 - (k * A * d) * hs
  have h4 : A * (k * d + U * s ^ 2) = 0 := by linear_combination h3
  rcases mul_eq_zero.mp h4 with h5 | h5
  · exact absurd h5 hA
  · field_simp; linarith

theorem amplitude_equation (A A' d U k s c : ℝ) (hk : k ≠ 0)
    (hs : s ^ 2 + c ^ 2 = 1)
    (h1 : A' * s + A * d * c = 0) (h2 : k * A' * c - k * A * d * s = U * A * s) :
    A' = (U / k) * A * s * c := by
  have h3 : k * A' = U * A * s * c := by
    linear_combination (k * s) * h1 + c * h2 - (k * A') * hs
  field_simp; linarith

theorem born_first_iteration (U k r : ℝ) :
    -(U / k) * Real.sin (k * r + 0) ^ 2 = -(U / k) * Real.sin (k * r) ^ 2 := by
  rw [add_zero]

theorem scattering_length_equation (U k r a a' : ℝ) (hk : k ≠ 0)
    (h : -(k * a') = -(U / k) * (k ^ 2 * (r - a) ^ 2)) : a' = U * (r - a) ^ 2 := by
  have : k * a' = k * (U * (r - a) ^ 2) := by
    have e : (U / k) * (k ^ 2 * (r - a) ^ 2) = k * (U * (r - a) ^ 2) := by
      first | (field_simp; ring) | field_simp
    linarith
  exact mul_left_cancel₀ hk this

theorem critical_depth : 2.467 < Real.pi ^ 2 / 4 ∧ Real.pi ^ 2 / 4 < 2.468 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor <;> nlinarith

end WikiPhysics.VariablePhase
