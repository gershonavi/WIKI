import WikiPhysics.Basic

/-!
# Frenkel exciton (אקסיטון פרנקל)

No experimental axiom. The transition dipole 10 debye (3.33564 × 10⁻²⁹ C m), the distance 1 nm and
`k_e = 8.9875517923 × 10⁹` are model input numbers.

Exact checks:
* dipole–dipole coupling of parallel dipoles at angle θ to the chain axis is proportional to
  `1 − 3cos²θ`; it vanishes at the magic angle, `cos²θ = 1/3`, and equals −2 for θ = 0 (head-to-tail);
* nearest-neighbour exciton band `E(k) = 2J cos(ka)`: the band edges are `±2J` (k = 0 and k = π/a),
  bandwidth 4|J|;
* coupling scale `k_e μ²/r³` for 10 D at 1 nm is between 0.0624 and 0.0625 eV
  (stated as `0.0624·e·r³ < k_e μ² < 0.0625·e·r³`);
* exchange narrowing over N coherent molecules: width `W/√N` — for N = 16 the line is 4 times narrower;
  superradiant rate `N γ`.
-/

namespace WikiPhysics.FrenkelExciton

open WikiPhysics Real

theorem magic_angle (c : ℝ) (h : c ^ 2 = 1 / 3) : 1 - 3 * c ^ 2 = 0 := by rw [h]; norm_num

theorem head_to_tail : (1 : ℝ) - 3 * Real.cos 0 ^ 2 = -2 := by rw [Real.cos_zero]; norm_num

theorem band_edges (J : ℝ) : 2 * J * Real.cos 0 = 2 * J ∧ 2 * J * Real.cos π = -(2 * J) := by
  rw [Real.cos_zero, Real.cos_pi]; constructor <;> ring

theorem coupling_scale :
    0.0624 * e * (1e-9) ^ 3 < 8.9875517923e9 * (3.33564e-29) ^ 2 ∧
      8.9875517923e9 * (3.33564e-29 : ℝ) ^ 2 < 0.0625 * e * (1e-9) ^ 3 := by
  unfold e; constructor <;> norm_num

theorem exchange_narrowing (W : ℝ) : W / Real.sqrt 16 = W / 4 := by
  rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

end WikiPhysics.FrenkelExciton
