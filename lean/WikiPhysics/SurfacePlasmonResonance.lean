import WikiPhysics.Basic

/-!
# Surface plasmon resonance (תהודת פלזמון משטחי)

* Matching condition for gold at 633 nm (real part of the permittivity −11.7) with glass 1.515, for air and water.
* Sensitivity `dn_sp/dn = (n_sp/n)³` from `1/n_sp² = 1/n² + 1/ε_m`.
* Binding kinetics: the solution of the rate equation, equilibrium occupancy, the worked numbers.

**No experimental axiom**: the permittivity and refractive indices are rounded table values used as inputs,
and the kinetic constants are an example. Finite film thickness (1–2 degrees) is neglected in the formula and
treated only in the figure.
* `dispersion`: the matching condition squared gives `k² = ε_m ε_d/(ε_m + ε_d)` (units ω/c); `rate_line`, `r_max`, `film_width` (rounded optical constants).
-/

namespace WikiPhysics.SurfacePlasmonResonance

open Real

noncomputable section

/-- squared effective index `ε_m ε_d/(ε_m+ε_d)` -/
def nsp2 (em ed : ℝ) : ℝ := em * ed / (em + ed)
theorem inverse_form (em ed : ℝ) (h1 : em ≠ 0) (h2 : ed ≠ 0) (h3 : em + ed ≠ 0) :
    1 / nsp2 em ed = 1 / ed + 1 / em := by unfold nsp2; field_simp
theorem air_index : 1.0456 ^ 2 < nsp2 (-11.7) 1 ∧ nsp2 (-11.7) 1 < 1.0458 ^ 2 := by
  unfold nsp2; constructor <;> norm_num
theorem water_index : 1.443 ^ 2 < nsp2 (-11.7) (1.33 ^ 2) ∧ nsp2 (-11.7) (1.33 ^ 2) < 1.444 ^ 2 := by
  unfold nsp2; constructor <;> norm_num
/-- light in air cannot match: the index exceeds 1 -/
theorem no_direct_coupling : 1 < nsp2 (-11.7) 1 := by unfold nsp2; norm_num
/-- light in the glass can: the sine is below 1 -/
theorem prism_coupling : nsp2 (-11.7) (1.33 ^ 2) < 1.515 ^ 2 := by unfold nsp2; norm_num

/-- implicit derivative: from `s⁻² = n⁻² + const`, `s'/s³ = 1/n³` -/
theorem sensitivity (s : ℝ → ℝ) (n s' : ℝ) (hn : n ≠ 0) (hs : s n ≠ 0) (h : HasDerivAt s s' n)
    (e : HasDerivAt (fun x => (s x ^ 2)⁻¹) (-(2 * n) / (n ^ 2) ^ 2) n) : s' = (s n / n) ^ 3 := by
  have t : HasDerivAt (fun x => (s x ^ 2)⁻¹) _ n := (h.pow 2).inv (pow_ne_zero 2 hs)
  have h3 := e.unique t
  have h4 : -(2 * n) / (n ^ 2) ^ 2 = -(2 * s n * s') / ((s n) ^ 2) ^ 2 := by
    rw [h3]; norm_num [Pi.pow_apply]
  rw [div_eq_div_iff (by positivity) (by positivity)] at h4
  have h5 : (2 * n * s n) * (s n ^ 3 - n ^ 3 * s') = 0 := by linear_combination -h4
  have h6 := (mul_eq_zero.mp h5).resolve_left (by positivity)
  rw [div_pow, eq_div_iff (pow_ne_zero 3 hn)]
  linarith
theorem sensitivity_number : |((1.4436 : ℝ) / 1.33) ^ 3 - 1.279| < 0.001 ∧
    |(1.279 : ℝ) / (1.515 * 0.303) - 2.786| < 0.001 := by
  constructor <;> rw [abs_lt] <;> constructor <;> norm_num
/-- `cos θ`: `0.303² = 1 − (1.4436/1.515)²` within 0.001 -/
theorem cosine : |(0.303 : ℝ) ^ 2 - (1 - (1.4436 / 1.515) ^ 2)| < 0.001 := by rw [abs_lt]; constructor <;> norm_num

/-! ## Kinetics -/

/-- `R = Req (1 − e^{−kt})` solves `R' = a − k R` with `Req = a/k` -/
theorem association (a k t : ℝ) (hk : k ≠ 0) :
    HasDerivAt (fun s => a / k * (1 - Real.exp (-k * s))) (a - k * (a / k * (1 - Real.exp (-k * t)))) t := by
  have h1 : HasDerivAt (fun s : ℝ => -k * s) (-k) t := by simpa using (hasDerivAt_id t).const_mul (-k)
  have h := (h1.exp.const_sub 1).const_mul (a / k)
  convert h using 1
  field_simp
  ring
theorem equilibrium (ka kd C Rm : ℝ) (h1 : 0 < ka) (h2 : 0 < kd) (hC : 0 < C) :
    ka * C * Rm / (ka * C + kd) = Rm * (C / (C + kd / ka)) := by
  have a : ka * C + kd ≠ 0 := by positivity
  have b : C + kd / ka ≠ 0 := by positivity
  field_simp
theorem worked : (1e-3 : ℝ) / 1e5 = 1e-8 ∧ (1e5 : ℝ) * 1e-8 + 1e-3 = 2e-3 ∧ (1 : ℝ) / 2e-3 = 500 := by norm_num
theorem half_life : 693 < Real.log 2 / 1e-3 ∧ Real.log 2 / 1e-3 < 693.2 := by
  have h1 := Real.log_two_gt_d9; have h2 := Real.log_two_lt_d9
  norm_num at h1 h2
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num; linarith
  · rw [div_lt_iff₀ (by norm_num)]; norm_num; linarith

theorem dispersion (k2 em ed : ℝ) (h1 : em - ed ≠ 0) (h2 : em + ed ≠ 0)
    (H : em ^ 2 * (k2 - ed) = ed ^ 2 * (k2 - em)) : k2 = em * ed / (em + ed) := by
  rw [eq_div_iff h2]
  have k : (em - ed) * (k2 * (em + ed)) = (em - ed) * (em * ed) := by linear_combination H
  exact mul_left_cancel₀ h1 k
theorem rate_line : ((4e-3 - 2e-3) / (30e-9 - 10e-9) : ℝ) = 1e5 ∧ (2e-3 - 1e5 * 10e-9 : ℝ) = 1e-3 := by
  constructor <;> norm_num
theorem r_max : (1000 * 2 * (30 / 150) : ℝ) = 400 ∧ (1000 * 2 * (300 / 150000) : ℝ) = 4 := by constructor <;> norm_num
theorem film_width : |(0.633 / (4 * 3.14159 * 0.014) : ℝ) - 3.6| < 0.01 ∧ |(2 * 0.014 / (1.515 * 0.303) : ℝ) - 0.061| < 0.0001 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

end

end WikiPhysics.SurfacePlasmonResonance
