import WikiPhysics.Basic

/-!
# Hopf–Bronstein relation (יחס הופף–ברונשטיין)

**No experimental axiom.** The relation is an exact result for an idealised (grey,
plane-parallel, radiative-equilibrium) atmosphere; real stellar atmospheres are not grey,
so there is no measured number it should reproduce. Proved here:
* the Eddington solution: from `K = J/3`, `K = Hτ + K₀` and `J(0) = 2H` follows
  `J = 3H(τ + 2/3)`; it gives `T⁴(0) = T_eff⁴/2` and `T(2/3) = T_eff`;
* the exact surface value: the moment relations of the H-function give
  `J(0) = √3 F/(4π)`, which equals `(3F/4π) q(0)` exactly when `q(0) = 1/√3`, and then
  `T₀⁴/T_eff⁴ = (3/4)(1/√3) = √3/4`;
* the flux consistency `2π · (√3/(4π)) · (2/√3) = 1`;
* the number: `0.811⁴ < √3/4 < 0.8113⁴`, i.e. `T₀/T_eff ∈ (0.811, 0.8113)`.
The tabulated values of the Hopf function q(τ) in the article come from a numerical
solution and are not formalised.
-/

namespace WikiPhysics.HopfBronstein

theorem eddington_solution (J K H K0 τ : ℝ) (hclose : K = J / 3) (hK : K = H * τ + K0)
    (hsurf : 3 * K0 = 2 * H) : J = 3 * H * (τ + 2 / 3) := by
  linarith

theorem eddington_surface : (3:ℝ) / 4 * (0 + 2 / 3) = 1 / 2 := by norm_num

theorem eddington_two_thirds : (3:ℝ) / 4 * (2 / 3 + 2 / 3) = 1 := by norm_num

theorem surface_q (F q0 : ℝ) (hF : F ≠ 0)
    (h : Real.sqrt 3 * F / (4 * Real.pi) = 3 * F / (4 * Real.pi) * q0) :
    q0 = 1 / Real.sqrt 3 := by
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have hs2 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hc : F / (4 * Real.pi) ≠ 0 := div_ne_zero hF (by positivity)
  have h2 : F / (4 * Real.pi) * Real.sqrt 3 = F / (4 * Real.pi) * (3 * q0) := by
    calc F / (4 * Real.pi) * Real.sqrt 3 = Real.sqrt 3 * F / (4 * Real.pi) := by ring
      _ = 3 * F / (4 * Real.pi) * q0 := h
      _ = F / (4 * Real.pi) * (3 * q0) := by ring
  have h3 : Real.sqrt 3 = 3 * q0 := mul_left_cancel₀ hc h2
  rw [eq_div_iff hs]
  linear_combination (-(1/3) * Real.sqrt 3) * h3 + (1/3) * hs2

theorem hopf_bronstein : (3:ℝ) / 4 * (1 / Real.sqrt 3) = Real.sqrt 3 / 4 := by
  have hs : (0:ℝ) < Real.sqrt 3 := by positivity
  have hs2 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [show (3:ℝ) / 4 * (1 / Real.sqrt 3) = 3 / (4 * Real.sqrt 3) by ring]
  rw [div_eq_div_iff (by positivity) (by norm_num)]
  linear_combination (-4) * hs2

theorem flux_consistency : 2 * Real.pi * (Real.sqrt 3 / (4 * Real.pi)) * (2 / Real.sqrt 3) = 1 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  first
  | (field_simp; ring)
  | field_simp

theorem surface_ratio_bounds : (0.811:ℝ) ^ 4 < Real.sqrt 3 / 4 ∧ Real.sqrt 3 / 4 < (0.8113:ℝ) ^ 4 := by
  have h1 : (1.73205:ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 3 < (1.73206:ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> nlinarith

end WikiPhysics.HopfBronstein
