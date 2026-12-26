import WikiPhysics.Basic

/-!
# Becker–Döring equations (משוואות בקר–דרינג)

**No experimental axiom**: the steady-state solution and the classical
critical-cluster algebra are checked.

* `telescoping`: `∑_{n<G} (r n − r (n+1)) = r 0 − r G` — the step that turns the
  steady-state flux equations into `J = [∑ 1/(a_n c₁ C_n)]⁻¹`;
* `steady_flux`: if `J = w_n⁻¹ (r_n − r_{n+1})` for every `n < G` with `w_n > 0`,
  then `J · ∑ w_n = r_0 − r_G`;
* `critical_point`: with `x = n^{1/3}`, `f(x) = −L x³ + θ x²` has `f'(2θ/3L) = 0`;
* `barrier`: `f(2θ/3L) = 4θ³/(27L²)`;
* `water_numbers`: `θ = 9.62`, `L = 1.4816`: `n* ∈ (80.5, 81.5)`, barrier `∈ (59.9, 60.3)`.
-/

namespace WikiPhysics.BeckerDoring

open Finset

theorem telescoping (r : ℕ → ℝ) (G : ℕ) :
    ∑ n ∈ range G, (r n - r (n + 1)) = r 0 - r G := by
  rw [sum_range_sub']

theorem steady_flux (r w : ℕ → ℝ) (J : ℝ) (G : ℕ) (hw : ∀ n, 0 < w n)
    (h : ∀ n, n < G → J * w n = r n - r (n + 1)) :
    J * ∑ n ∈ range G, w n = r 0 - r G := by
  rw [mul_sum, ← telescoping r G]
  apply sum_congr rfl
  intro n hn
  exact h n (mem_range.mp hn)

theorem critical_point (θ L : ℝ) (hL : L ≠ 0) :
    -3 * L * (2 * θ / (3 * L)) ^ 2 + 2 * θ * (2 * θ / (3 * L)) = 0 := by
  field_simp; ring

theorem barrier (θ L : ℝ) (hL : L ≠ 0) :
    -L * (2 * θ / (3 * L)) ^ 3 + θ * (2 * θ / (3 * L)) ^ 2 = 4 * θ ^ 3 / (27 * L ^ 2) := by
  field_simp; ring

theorem water_numbers :
    80.5 < (2 * 9.62 / (3 * 1.4816) : ℝ) ^ 3 ∧ (2 * 9.62 / (3 * 1.4816) : ℝ) ^ 3 < 81.5 ∧
    59.9 < (4 * 9.62 ^ 3 / (27 * 1.4816 ^ 2) : ℝ) ∧ (4 * 9.62 ^ 3 / (27 * 1.4816 ^ 2) : ℝ) < 60.3 := by
  norm_num

end WikiPhysics.BeckerDoring
