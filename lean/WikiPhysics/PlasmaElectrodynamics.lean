import Mathlib

/-!
# Plasma electrodynamics — basic dispersion relations

No experimental axiom. Checked: the transverse-wave dispersion ω = √(ω_p² + c²k²)
(group velocity, v_g v_ph = c², v_g < c), the Debye–Yukawa screening solution,
and the worked numbers.
-/

namespace WikiPhysics.PlasmaElectrodynamics

open Real

/-- Group velocity of an electromagnetic wave in a plasma: `dω/dk = c² k / ω`. -/
theorem group_velocity (ωp c k : ℝ) (hω : 0 < ωp ^ 2 + c ^ 2 * k ^ 2) :
    HasDerivAt (fun k => Real.sqrt (ωp ^ 2 + c ^ 2 * k ^ 2))
      (c ^ 2 * k / Real.sqrt (ωp ^ 2 + c ^ 2 * k ^ 2)) k := by
  have h1 : HasDerivAt (fun k : ℝ => ωp ^ 2 + c ^ 2 * k ^ 2) (c ^ 2 * (2 * k)) k := by
    have := ((hasDerivAt_id k).pow 2).const_mul (c ^ 2)
    simpa using this.const_add (ωp ^ 2)
  have h2 := h1.sqrt hω.ne'
  convert h2 using 1
  have hs : Real.sqrt (ωp ^ 2 + c ^ 2 * k ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hω).ne'
  first | (field_simp; ring) | field_simp

/-- Phase × group velocity = c². -/
theorem vph_vg (ω c k : ℝ) (hω : ω ≠ 0) (hk : k ≠ 0) : (ω / k) * (c ^ 2 * k / ω) = c ^ 2 := by
  first | (field_simp; ring) | field_simp

/-- The group velocity is below c when ω_p > 0. -/
theorem vg_lt_c (ωp c k : ℝ) (hp : 0 < ωp) (hc : 0 < c) :
    c ^ 2 * |k| < c * Real.sqrt (ωp ^ 2 + c ^ 2 * k ^ 2) := by
  have h : c * |k| < Real.sqrt (ωp ^ 2 + c ^ 2 * k ^ 2) := by
    rw [Real.lt_sqrt (by positivity)]
    have : (c * |k|) ^ 2 = c ^ 2 * k ^ 2 := by rw [mul_pow, sq_abs]
    nlinarith
  nlinarith

/-- Debye screening: `u(r) = A e^{-r/λ}` (u = r φ) satisfies `u'' = u / λ²`. -/
theorem yukawa (A lam r : ℝ) (hl : lam ≠ 0) :
    HasDerivAt (fun r => -(A / lam) * Real.exp (-r / lam)) (A / lam ^ 2 * Real.exp (-r / lam)) r := by
  have h1 : HasDerivAt (fun r : ℝ => -r / lam) (-1 / lam) r := by
    simpa using ((hasDerivAt_id r).neg).div_const lam
  have h2 := (h1.exp).const_mul (-(A / lam))
  convert h2 using 1
  first | (field_simp; ring) | field_simp

/-- Ionospheric cutoff: f_p = 8.98 √n Hz with n = 10^12 m⁻³ gives 8.98 MHz. -/
theorem iono_cutoff : (8.98:ℝ) * Real.sqrt (10 ^ 12) = 8.98e6 := by
  rw [show (10:ℝ) ^ 12 = (10 ^ 6) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Collisionless skin depth c/ω_p at n = 10^18 m⁻³ (ω_p = 5.64e10 s⁻¹) ∈ (5.31, 5.32) mm. -/
theorem skin_depth : (5.31e-3:ℝ) < 299792458 / 5.64e10 ∧ (299792458:ℝ) / 5.64e10 < 5.32e-3 := by
  constructor <;> norm_num

end WikiPhysics.PlasmaElectrodynamics
