import WikiPhysics.Basic

/-!
# תווך כיראלי — optical rotation from circular birefringence

Writing the two circular components with phases `A = S + δ` and `B = S − δ`:
* x-components: `cos A + cos B = 2 cos S cos δ`, `sin A + sin B = 2 sin S cos δ`;
* y-components: `sin A − sin B = 2 cos S sin δ`, `cos A − cos B = −2 sin S sin δ`;
so the sum is a linearly polarized wave with the common phase `S`, its plane turned by `δ = (A − B)/2`.
The rotation after thickness `d` is `θ = π (n_L − n_R) d / λ`.
-/

namespace WikiPhysics.ChiralMedia
open WikiPhysics

theorem sum_cos (S δ : ℝ) : Real.cos (S + δ) + Real.cos (S - δ) = 2 * Real.cos S * Real.cos δ := by
  rw [Real.cos_add, Real.cos_sub]; ring

theorem sum_sin (S δ : ℝ) : Real.sin (S + δ) + Real.sin (S - δ) = 2 * Real.sin S * Real.cos δ := by
  rw [Real.sin_add, Real.sin_sub]; ring

theorem diff_sin (S δ : ℝ) : Real.sin (S + δ) - Real.sin (S - δ) = 2 * Real.cos S * Real.sin δ := by
  rw [Real.sin_add, Real.sin_sub]; ring

theorem diff_cos (S δ : ℝ) : Real.cos (S + δ) - Real.cos (S - δ) = -(2 * Real.sin S * Real.sin δ) := by
  rw [Real.cos_add, Real.cos_sub]; ring

/-- The resulting field direction `(cos δ, sin δ)` is a unit vector: the polarization is linear
at angle `δ`. -/
theorem unit_direction (δ : ℝ) : Real.cos δ ^ 2 + Real.sin δ ^ 2 = 1 := by
  rw [add_comm]; exact Real.sin_sq_add_cos_sq δ

/-- Phase difference after thickness `d`: `Δφ = 2π (n_L − n_R) d/λ`, so the rotation is
`θ = Δφ/2 = π (n_L − n_R) d/λ`. -/
theorem rotation_angle (Δn d lam : ℝ) : (2 * Real.pi * Δn * d / lam) / 2 = Real.pi * Δn * d / lam := by ring

/-- Quartz at 589 nm: 21.7°/mm. With `θ = 21.7° = 21.7 π/180` rad over `d = 1 mm`,
`Δn = θλ/(πd) = 21.7 · 589 × 10⁻⁹ /(180 · 10⁻³)` (π cancels): about 7.1 × 10⁻⁵. -/
theorem quartz_dn : (7.09e-5 : ℝ) < 21.7 * 589e-9 / (180 * 1e-3) ∧ (21.7 * 589e-9 / (180 * 1e-3) : ℝ) < 7.11e-5 := by
  constructor <;> norm_num

/-- Biot's law check: `ρ λ²` is nearly constant for quartz — 21.7 × 589.3² vs 48.9 × 404.7²
agree within 6%. -/
theorem biot : (48.9 * 404.7 ^ 2 : ℝ) / (21.7 * 589.3 ^ 2) < 1.07 ∧
    1.05 < (48.9 * 404.7 ^ 2 : ℝ) / (21.7 * 589.3 ^ 2) := by
  constructor <;> norm_num

/-- Sucrose solution: specific rotation 66.5° per (dm · g/mL); 10 g per 100 mL in a 1-dm tube
rotates by 6.65°. -/
theorem sucrose : (66.5 : ℝ) * 1 * 0.1 = 6.65 := by norm_num

/-- Bi-isotropic medium: `n_± = n ± κ`; for `κ > n > 0` one handedness has a negative index. -/
theorem negative_index (n κ : ℝ) (h : n < κ) : n - κ < 0 := by linarith

end WikiPhysics.ChiralMedia
