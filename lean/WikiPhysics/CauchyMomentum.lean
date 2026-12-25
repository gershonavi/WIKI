import WikiPhysics.Basic

/-!
# Cauchy momentum equation (משוואת התנע של קושי)

**No experimental axiom.** The article's examples (hydrostatics, rotating bucket, channel
flow, Torricelli) are exact solutions of the equation evaluated with textbook inputs.

Checks:
* `lamb_x`, `lamb_y`: for any 2-D velocity field (values `u₁, u₂` and partial derivatives
  as free variables) the convective acceleration equals the Lamb form
  `∇(|u|²/2) − u × ω`, with `ω = ∂ₓu₂ − ∂ᵧu₁`;
* `shear_flow_no_acceleration`: for simple shear `u = (γy, 0)` both sides vanish;
* `poiseuille_first`, `poiseuille_second`: `u(y) = (G/2μ)(hy − y²)` has `u' = (G/2μ)(h − 2y)`
  and `u'' = −G/μ`, i.e. it solves `0 = G + μu''` (pressure gradient `−G`);
* `bucket_pressure`: `p(r) = ρΩ²r²/2` has `dp/dr = ρΩ²r` (radial momentum balance), and
  `bucket_height`: for `Ω = 2π s⁻¹`, `r = 0.1 m` the free surface rises by
  `Ω²r²/2g ∈ (0.02012, 0.02013)` m;
* `hydrostatic`: `ρ g h = 1000·9.81·10 = 98100 Pa`;
* `torricelli`: `√(2·9.81·5) ∈ (9.90, 9.91)` m/s.
-/

namespace WikiPhysics.CauchyMomentum

theorem lamb_x (u1 u2 dxu1 dyu1 dxu2 : ℝ) :
    u1 * dxu1 + u2 * dyu1 = (u1 * dxu1 + u2 * dxu2) - u2 * (dxu2 - dyu1) := by ring

theorem lamb_y (u1 u2 dxu2 dyu2 dyu1 : ℝ) :
    u1 * dxu2 + u2 * dyu2 = (u1 * dyu1 + u2 * dyu2) + u1 * (dxu2 - dyu1) := by ring

theorem shear_flow_no_acceleration (γ y : ℝ) :
    (γ * y) * 0 + 0 * γ = 0 ∧ ((γ * y) * 0 + 0 * 0) - 0 * (0 - γ) = 0 := by
  constructor <;> ring

theorem poiseuille_first (G μ h y : ℝ) :
    HasDerivAt (fun s => G / (2 * μ) * (h * s - s ^ 2)) (G / (2 * μ) * (h - 2 * y)) y := by
  have h1 : HasDerivAt (fun s : ℝ => h * s - s ^ 2) (h * 1 - 2 * y) y := by
    have := ((hasDerivAt_id' y).const_mul h).sub (hasDerivAt_pow 2 y)
    convert this using 1
    simp
  have h2 := h1.const_mul (G / (2 * μ))
  convert h2 using 1
  ring

theorem poiseuille_second (G μ h y : ℝ) (hμ : μ ≠ 0) :
    HasDerivAt (fun s => G / (2 * μ) * (h - 2 * s)) (-G / μ) y := by
  have h1 : HasDerivAt (fun s : ℝ => h - 2 * s) (-(2 * 1)) y :=
    ((hasDerivAt_id' y).const_mul 2).const_sub h
  have h2 := h1.const_mul (G / (2 * μ))
  convert h2 using 1
  field_simp
  try ring

theorem bucket_pressure (ρ Ω r : ℝ) :
    HasDerivAt (fun s => ρ * Ω ^ 2 * s ^ 2 / 2) (ρ * Ω ^ 2 * r) r := by
  have h1 := ((hasDerivAt_pow 2 r).const_mul (ρ * Ω ^ 2)).div_const 2
  convert h1 using 1
  push_cast; ring

theorem bucket_height :
    (0.02012:ℝ) < (2 * Real.pi) ^ 2 * 0.1 ^ 2 / (2 * 9.81) ∧
      (2 * Real.pi) ^ 2 * 0.1 ^ 2 / (2 * 9.81) < (0.02013:ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

theorem hydrostatic : (1000:ℝ) * 9.81 * 10 = 98100 := by norm_num

theorem torricelli : (9.90:ℝ) < Real.sqrt (2 * 9.81 * 5) ∧ Real.sqrt (2 * 9.81 * 5) < 9.91 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

end WikiPhysics.CauchyMomentum
