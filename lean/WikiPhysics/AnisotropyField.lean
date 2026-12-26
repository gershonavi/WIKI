import WikiPhysics.Basic

/-!
# Anisotropy field (שדה אנאיזוטרופיה)

**No experimental axiom**: the Stoner–Wohlfarth model is checked; material
constants (`K₁`, `M_s`) are handbook inputs.

* `effective_field`: `K₁θ² + (1/2)μ₀M_sHθ² = (1/2)μ₀M_s(H + H_K)θ²` with
  `H_K = 2K₁/(μ₀M_s)`;
* `stability`: for `e(θ) = sin²θ + 2h cos θ`, `e''(0) = 2 − 2h`, so the state
  `θ = 0` is stable iff `h < 1` (second derivative as a `HasDerivAt` chain);
* `cobalt`: `2·4.5e5/(1.79/(4π·1e-7)) ∈ (0.63, 0.64)` T;
* `switching_45`: with `c = cos^{2/3} = sin^{2/3}`, `(2c)^{3}` vs `(1/2)⁻²`:
  if `c³ = 1/2` then `(2c)³ = 4`, so `h_sw = (2c)^{-3/2} = 1/2`.
-/

namespace WikiPhysics.AnisotropyField

theorem effective_field (K Ms H θ μ0 : ℝ) (hμ : μ0 ≠ 0) (hM : Ms ≠ 0) :
    K * θ ^ 2 + 1 / 2 * (μ0 * Ms) * H * θ ^ 2 = 1 / 2 * (μ0 * Ms) * (H + 2 * K / (μ0 * Ms)) * θ ^ 2 := by
  field_simp; ring

theorem stability (h : ℝ) :
    HasDerivAt (fun θ => 2 * Real.sin θ * Real.cos θ - 2 * h * Real.sin θ) (2 - 2 * h) 0 := by
  have h1 := ((Real.hasDerivAt_sin 0).const_mul 2).mul (Real.hasDerivAt_cos 0)
  have h2 := (Real.hasDerivAt_sin 0).const_mul (2 * h)
  have := h1.sub h2
  convert this using 1
  simp

theorem cobalt :
    0.63 < 2 * 4.5e5 / (1.79 / (4 * Real.pi * 1e-7)) ∧ 2 * 4.5e5 / (1.79 / (4 * Real.pi * 1e-7)) < 0.64 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have e : 2 * 4.5e5 / (1.79 / (4 * Real.pi * 1e-7)) = Real.pi * (2 * 4.5e5 * 4 * 1e-7 / 1.79) := by
    first | (field_simp; ring) | field_simp
  rw [e]; constructor <;> nlinarith

theorem switching_45 (c : ℝ) (hc : c ^ 3 = 1 / 2) : (2 * c) ^ 3 = 4 := by
  rw [mul_pow, hc]; norm_num

end WikiPhysics.AnisotropyField
