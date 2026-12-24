import WikiPhysics.Basic

/-!
# Bell's spaceship paradox — the rest distance grows by γ (exact, no experiment)

A thought experiment: no measured value exists, so the file has **no experimental axiom**.
Units with c = 1; 0 ≤ v < 1, γ² = 1/(1 − v²).

* `rest_length_lorentz`: if both ships end with velocity v and stay L apart in S, the Lorentz
  transformation gives the rest separation γ(x_B − vt) − γ(x_A − vt) = γL.
* `dewan_route`: Dewan's route through simultaneity, L/γ + γ v² L = γL.
* `gamma_06`: for v = 0.6, γ = 1.25 (γ² = 1/0.64): a thread of rest length L must stretch by 25 %.
* `delay_example`: the start-time offset γvL/c² for v = 0.6c and L = 1 km is between 2.50 and 2.51 μs.
* `born_rigid_ratio`: Born rigidity needs α₂ = α₁/(1 + α₁L'/c²) < α₁ for the leading ship
  (for every positive α₁ and L').
-/

namespace WikiPhysics.BellSpaceship

theorem rest_length_lorentz (γ v t xA L : ℝ) :
    γ * (xA + L - v * t) - γ * (xA - v * t) = γ * L := by ring

theorem dewan_route (v L γ : ℝ) (hγ : 0 < γ) (hdef : γ ^ 2 * (1 - v ^ 2) = 1) :
    L / γ + γ * v ^ 2 * L = γ * L := by
  have hne : γ ≠ 0 := ne_of_gt hγ
  have hinv : γ⁻¹ = γ * (1 - v ^ 2) := by
    calc γ⁻¹ = γ⁻¹ * (γ ^ 2 * (1 - v ^ 2)) := by rw [hdef, mul_one]
      _ = γ * (1 - v ^ 2) * (γ⁻¹ * γ) := by ring
      _ = γ * (1 - v ^ 2) := by rw [inv_mul_cancel₀ hne, mul_one]
  rw [div_eq_mul_inv, hinv]; ring

theorem gamma_06 : (1.25 : ℝ) ^ 2 * (1 - 0.6 ^ 2) = 1 := by norm_num

theorem delay_example : (2.50e-6 : ℝ) < 1.25 * 0.6 * c * 1000 / c ^ 2 ∧
    (1.25 : ℝ) * 0.6 * c * 1000 / c ^ 2 < 2.51e-6 := by
  unfold c; constructor <;> norm_num

theorem born_rigid_ratio (a1 L' cc : ℝ) (ha : 0 < a1) (hL : 0 < L') (hc : 0 < cc) :
    a1 / (1 + a1 * L' / cc ^ 2) < a1 := by
  have hpos : 0 < a1 * L' / cc ^ 2 := by positivity
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

end WikiPhysics.BellSpaceship
