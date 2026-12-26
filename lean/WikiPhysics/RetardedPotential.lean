import Mathlib

/-!
# Retarded potentials

No experimental axiom. Checked: outgoing spherical-wave structure `r φ = f(t - r/c)`,
the retarded-time solution for a uniformly moving charge on the observation axis,
the Liénard–Wiechert on-axis identity `R_ret (1 - v/c) = x - v t`, and the
Earth–Moon light delay.
-/

namespace WikiPhysics.RetardedPotential

/-- `u(r,t) = f(t - r/c)`: `∂u/∂r = -f'/c` and `∂u/∂t = f'`, so `u_r = -u_t / c`. -/
theorem outgoing (f f' : ℝ → ℝ) (hf : ∀ s, HasDerivAt f (f' s) s) (c r t : ℝ) (hc : c ≠ 0) :
    HasDerivAt (fun r => f (t - r / c)) (-(f' (t - r / c)) / c) r ∧
    HasDerivAt (fun t => f (t - r / c)) (f' (t - r / c)) t := by
  constructor
  · have h1 : HasDerivAt (fun r : ℝ => t - r / c) (-(1 / c)) r := by
      simpa using ((hasDerivAt_id r).div_const c).const_sub t
    have := (hf (t - r / c)).comp r h1
    convert this using 1
    first | (field_simp; ring) | field_simp | ring
  · have h1 : HasDerivAt (fun t : ℝ => t - r / c) 1 t := by
      simpa using (hasDerivAt_id t).sub_const (r / c)
    have := (hf (t - r / c)).comp t h1
    simpa using this

/-- Charge moving along x with speed v (< c), observer on the axis at x ahead:
`t_r = (t - x/c)/(1 - v/c)` satisfies the light-cone condition `c (t - t_r) = x - v t_r`. -/
theorem retarded_time (x v c t : ℝ) (hc : c ≠ 0) (h : 1 - v / c ≠ 0) :
    c * (t - (t - x / c) / (1 - v / c)) = x - v * ((t - x / c) / (1 - v / c)) := by
  have hcv : c - v ≠ 0 := by
    intro h0; apply h; field_simp; linarith
  rw [eq_sub_iff_add_eq]
  field_simp
  ring

/-- On the axis the Liénard–Wiechert denominator equals the present distance:
`R_ret (1 - v/c) = x - v t` with `R_ret = c (t - t_r)`. -/
theorem lw_axis (x v c t : ℝ) (hc : c ≠ 0) (h : 1 - v / c ≠ 0) :
    c * (t - (t - x / c) / (1 - v / c)) * (1 - v / c) = x - v * t := by
  rw [mul_assoc, sub_mul, div_mul_cancel₀ _ h]
  have e1 : c * (v / c) = v := by field_simp
  have e2 : c * (x / c) = x := by field_simp
  calc c * (t * (1 - v / c) - (t - x / c))
      = c * t - t * (c * (v / c)) - c * t + c * (x / c) := by ring
    _ = x - v * t := by rw [e1, e2]; ring

/-- Earth–Moon light delay: 3.844e8 m / c ∈ (1.282, 1.283) s. -/
theorem moon_delay : (1.282:ℝ) < 3.844e8 / 299792458 ∧ (3.844e8:ℝ) / 299792458 < 1.283 := by
  constructor <;> norm_num

end WikiPhysics.RetardedPotential
