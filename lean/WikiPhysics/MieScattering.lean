import WikiPhysics.Basic

/-!
# Mie scattering — פיזור מי

* No experimental axiom: refractive index and drop sizes are given numbers; the values of the exact series
  were computed numerically and are not proved.
* `rayleigh_cross_section`: dipole power divided by incident intensity gives (8π/3)k⁴a⁶K²; `rayleigh_Q`: divided by πa².
* `rayleigh_check`: the Rayleigh values at x = 0.1 and 0.5 for water. `sky`: (650/450)⁴ between 4.35 and 4.36.
* `antideriv`, `hulst_integral`: ∫₀¹ τ(1 − cos ρτ) dτ = ½ − sin ρ/ρ − (cos ρ − 1)/ρ², which is van de Hulst's formula.
* `extinction_of_water`: β = 2πa²n = 3w/(2ρa). `cloud`: β between 0.0628 and 0.0629 per metre.
* Not proved: the Mie coefficients, the optical theorem, the angular distribution.
-/

namespace WikiPhysics.MieScattering

noncomputable section

theorem rayleigh_cross_section (eps a k c0 K E : ℝ) (he : eps ≠ 0) (hc : c0 ≠ 0) (hE : E ≠ 0) :
    (k * c0) ^ 4 * (4 * Real.pi * eps * a ^ 3 * K * E) ^ 2 / (12 * Real.pi * eps * c0 ^ 3) /
      (1 / 2 * eps * c0 * E ^ 2) = 8 * Real.pi / 3 * k ^ 4 * a ^ 6 * K ^ 2 := by
  have hp := Real.pi_ne_zero
  first | (field_simp; ring) | field_simp

theorem rayleigh_Q (a k K : ℝ) (ha : a ≠ 0) :
    8 * Real.pi / 3 * k ^ 4 * a ^ 6 * K ^ 2 / (Real.pi * a ^ 2) = 8 / 3 * (k * a) ^ 4 * K ^ 2 := by
  have hp := Real.pi_ne_zero
  first | (field_simp; ring) | field_simp

theorem rayleigh_check :
    (1.128e-5 : ℝ) < 8 / 3 * 0.1 ^ 4 * ((1.333 ^ 2 - 1) / (1.333 ^ 2 + 2)) ^ 2 ∧
    8 / 3 * 0.1 ^ 4 * ((1.333 ^ 2 - 1) / (1.333 ^ 2 + 2)) ^ 2 < (1.129e-5 : ℝ) ∧
    (0.00705 : ℝ) < 8 / 3 * 0.5 ^ 4 * ((1.333 ^ 2 - 1) / (1.333 ^ 2 + 2)) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem sky : (4.35 : ℝ) < (650 / 450) ^ 4 ∧ (650 / 450 : ℝ) ^ 4 < 4.36 := by constructor <;> norm_num

/-- antiderivative of t(1 − cos rt) -/
def G (r t : ℝ) : ℝ := t ^ 2 / 2 - t * Real.sin (r * t) / r - Real.cos (r * t) / r ^ 2

theorem antideriv (r t : ℝ) (hr : r ≠ 0) : HasDerivAt (G r) (t * (1 - Real.cos (r * t))) t := by
  have h0 : HasDerivAt (fun s : ℝ => r * s) r t := by simpa using (hasDerivAt_id t).const_mul r
  have hs : HasDerivAt (fun s : ℝ => Real.sin (r * s)) (Real.cos (r * t) * r) t := h0.sin
  have hc : HasDerivAt (fun s : ℝ => Real.cos (r * s)) (-Real.sin (r * t) * r) t := h0.cos
  have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) (2 * t / 2) t := by
    simpa using (hasDerivAt_pow 2 t).div_const 2
  have h3 := ((hasDerivAt_id t).mul hs).div_const r
  have h4 := hc.div_const (r ^ 2)
  have h := (h2.sub h3).sub h4
  have e : t * (1 - Real.cos (r * t)) =
      2 * t / 2 - (1 * Real.sin (r * t) + id t * (Real.cos (r * t) * r)) / r - -Real.sin (r * t) * r / r ^ 2 := by
    simp only [id]
    first | (field_simp; ring) | field_simp
  rw [e]; exact h

theorem hulst_integral (r : ℝ) (hr : r ≠ 0) :
    4 * (∫ t in (0 : ℝ)..1, t * (1 - Real.cos (r * t))) =
      2 - 4 / r * Real.sin r + 4 / r ^ 2 * (1 - Real.cos r) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t _ => antideriv r t hr) (by apply Continuous.intervalIntegrable; fun_prop)
  rw [h]; unfold G; simp only [mul_one, mul_zero, Real.cos_zero, zero_mul, zero_div]
  ring

theorem extinction_of_water (n a d w : ℝ) (ha : a ≠ 0) (hd : d ≠ 0) (hw : w = n * (4 / 3 * Real.pi * a ^ 3) * d) :
    2 * Real.pi * a ^ 2 * n = 3 * w / (2 * d * a) := by
  rw [hw]; first | (field_simp; ring) | field_simp

theorem cloud : (0.0628 : ℝ) < 1e8 * (2 * Real.pi * 1e-5 ^ 2) ∧
    1e8 * (2 * Real.pi * 1e-5 ^ 2) < (0.0629 : ℝ) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor <;> norm_num <;> linarith

end

end WikiPhysics.MieScattering
