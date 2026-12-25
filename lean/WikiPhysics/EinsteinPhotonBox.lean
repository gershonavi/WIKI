import WikiPhysics.Basic

/-!
# Einstein's photon box (קופסת הפוטון של איינשטיין)

Experimental input (axiom): the gravitational redshift that Bohr's answer rests
on, measured by Pound & Snider (1964): ratio to the prediction `0.9990 ± 0.0076`.

Checks:
* `bohr_relation`: from `Δq·Δp ≥ ħ`, `Δp ≤ T g Δm`, `ΔT = T g Δq / c²` and
  `ΔE = Δm c²` (all positive), `ΔT · ΔE ≥ ħ` — the constants g, c, T cancel;
* `redshift_within_error_bar`: general relativity (ratio 1) lies inside the bar;
* `tower_shift`: `g h / c²` for `h = 22.5 m` lies between 2.45e-15 and 2.46e-15;
* `worked_example`: with `Δq = 1 μm`, `T = 1 s`, the product
  `(ħ c²/(T g Δq)) · (T g Δq/c²)` equals `ħ` (exact identity).
-/

namespace WikiPhysics.EinsteinPhotonBox

open WikiPhysics

theorem bohr_relation (hb dq dp T g dm dT dE cc : ℝ)
    (hdq : 0 < dq) (hcc : 0 < cc)
    (h1 : hb ≤ dq * dp) (h2 : dp ≤ T * g * dm) (h3 : dT = T * g * dq / cc) (h4 : dE = dm * cc) :
    hb ≤ dT * dE := by
  have e : dT * dE = T * g * dm * dq := by
    rw [h3, h4]; field_simp
  rw [e]
  have : dq * dp ≤ dq * (T * g * dm) := mul_le_mul_of_nonneg_left h2 (le_of_lt hdq)
  linarith

def ps_bar : Bar := pm 0.9990 0.0076
axiom ratio_meas : ℝ
axiom ratio_meas_in : ps_bar.mem ratio_meas

theorem redshift_within_error_bar : ps_bar.mem 1 := by
  constructor <;> norm_num [ps_bar]

theorem tower_shift : 2.45e-15 < (9.81:ℝ) * 22.5 / 299792458 ^ 2 ∧
    (9.81:ℝ) * 22.5 / 299792458 ^ 2 < 2.46e-15 := by
  constructor <;> norm_num

theorem worked_example (hb T g dq cc : ℝ) (hT : T ≠ 0) (hg : g ≠ 0) (hq : dq ≠ 0) (hc : cc ≠ 0) :
    hb * cc / (T * g * dq) * (T * g * dq / cc) = hb := by
  field_simp

end WikiPhysics.EinsteinPhotonBox
