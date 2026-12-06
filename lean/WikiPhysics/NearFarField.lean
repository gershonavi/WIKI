import WikiPhysics.Basic

/-!
# Near and far field (שדה קרוב ושדה רחוק)

* The three terms of the dipole field scale as 1/(kr)³, 1/(kr)², 1/(kr); they are equal at kr = 1,
  the quasi-static term dominates for kr < 1 and the radiation term for kr > 1.
  The boundary r = λ/2π ≈ 0.159 λ.
* Wave impedance of a Hertzian (short electric) dipole: with u = (kr)²,
  |Z/Z₀|² = (u² − u + 1)/(u² + u) = 1 − (2u − 1)/(u² + u).
  It equals Z₀ exactly at u = 1/2 (kr = 1/√2), dips below Z₀ (about 0.464 at u = 1.366)
  but never below 0.46·Z₀² (so |Z| > 255 Ω).
* Fraunhofer distance of a 70 m dish at 8.4 GHz: 2D²/λ ≈ 274.6 km.
* NFC at 13.56 MHz: λ/2π ≈ 3.5 m, so a few-cm link is deep in the reactive near field.
* Impedance of free space Z₀ = μ₀c. CODATA (2018: 376.730313668(57) Ω; 2022: 376.730313412(59) Ω);
  we take the bar 376.730313 ± 0.000001 Ω, which contains both.
  The pre-2019 exact value 4π·10⁻⁷·c ≈ 119.9169832π is inside; the popular "120π Ω" is excluded.
-/

namespace WikiPhysics.NearFarField

open Real

theorem near_order (x : ℝ) (h0 : 0 < x) (h1 : x < 1) : 1 / x < 1 / x ^ 2 ∧ 1 / x ^ 2 < 1 / x ^ 3 := by
  constructor
  · apply one_div_lt_one_div_of_lt (by positivity); nlinarith
  · apply one_div_lt_one_div_of_lt (by positivity); nlinarith [mul_pos h0 h0]

theorem far_order (x : ℝ) (h1 : 1 < x) : 1 / x ^ 3 < 1 / x ^ 2 ∧ 1 / x ^ 2 < 1 / x := by
  have h0 : 0 < x := by linarith
  constructor
  · apply one_div_lt_one_div_of_lt (by positivity); nlinarith [mul_pos h0 h0]
  · apply one_div_lt_one_div_of_lt (by positivity); nlinarith

theorem reactive_boundary : 0.159 < 1 / (2 * π) ∧ 1 / (2 * π) < 0.160 := by
  have hp1 := Real.pi_gt_d4
  have hp2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-! ## Wave impedance of a short electric dipole -/

/-- |x² + ix − 1|² written out. -/
theorem numerator_sq (x : ℝ) : (x ^ 2 - 1) ^ 2 + x ^ 2 = x ^ 4 - x ^ 2 + 1 := by ring

theorem ratio_form (u : ℝ) (hu : 0 < u) :
    (u ^ 2 - u + 1) / (u ^ 2 + u) = 1 - (2 * u - 1) / (u ^ 2 + u) := by
  have h : u ^ 2 + u ≠ 0 := by positivity
  rw [div_eq_iff h, sub_mul, div_mul_cancel₀ _ h]; ring

theorem equals_free_space (u : ℝ) (hu : 0 < u) :
    (u ^ 2 - u + 1) / (u ^ 2 + u) = 1 ↔ u = 1 / 2 := by
  rw [div_eq_one_iff_eq (by positivity)]
  constructor
  · intro h; linarith
  · rintro rfl; norm_num

theorem impedance_dips_below : (1.366 ^ 2 - 1.366 + 1) / (1.366 ^ 2 + 1.366 : ℝ) < 0.47 := by norm_num

theorem impedance_floor (u : ℝ) (hu : 0 < u) : 0.46 < (u ^ 2 - u + 1) / (u ^ 2 + u) := by
  rw [lt_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (u - 73 / 54)]

/-- Short range: u·|Z/Z₀|² = (u² − u + 1)/(u + 1) → 1 as u → 0, i.e. |Z| ≈ Z₀/(kr). -/
theorem short_range (u : ℝ) (hu : 0 < u) :
    u * ((u ^ 2 - u + 1) / (u ^ 2 + u)) = (u ^ 2 - u + 1) / (u + 1) := by
  rw [show u ^ 2 + u = u * (u + 1) by ring, mul_div_assoc', mul_div_mul_left _ _ hu.ne']

/-- Time-averaged radial Poynting flux ∝ Re(E_θ · conj H_φ). With y = 1/(kr):
E_θ ∝ (y³ − y) − i y², conj H_φ ∝ y − i y². The real part is −y², from the radiation terms alone:
the near-field terms carry no net power (they are 90° out of phase). The imaginary (reactive) part
is −y⁵, which dominates close to the source. -/
theorem poynting_real (y : ℝ) : (y ^ 3 - y) * y - (-y ^ 2) * (-y ^ 2) = -y ^ 2 := by ring

theorem poynting_imag (y : ℝ) : (y ^ 3 - y) * (-y ^ 2) + (-y ^ 2) * y = -y ^ 5 := by ring

/-! ## Examples -/

theorem dsn_fraunhofer :
    274000 < 2 * 70 ^ 2 * 8.4e9 / (299792458 : ℝ) ∧ 2 * 70 ^ 2 * 8.4e9 / (299792458 : ℝ) < 275000 := by
  constructor <;> norm_num

theorem nfc_boundary :
    3.5 < (299792458 : ℝ) / (13.56e6 * (2 * π)) ∧ (299792458 : ℝ) / (13.56e6 * (2 * π)) < 3.53 := by
  have hp1 := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-! ## Impedance of free space -/

axiom Z0 : ℝ
axiom Z0_bar : (pm 376.730313 0.000001).mem Z0

theorem mu0c_within_error_bar : (pm 376.730313 0.000001).mem (4 * π * 1e-7 * 299792458) := by
  have hp1 := Real.pi_gt_d20
  have hp2 := Real.pi_lt_d20
  unfold Bar.mem pm
  constructor <;> norm_num <;> linarith

theorem one_twenty_pi_excluded : ¬ (pm 376.730313 0.000001).mem (120 * π) := by
  have hp1 := Real.pi_gt_d2
  unfold Bar.mem pm
  intro h; norm_num at h; linarith [h.2]

/-! ## Worked examples (rule 2א) -/

/-- A 1 m dish at 12 GHz (λ = 2.5 cm): Fraunhofer distance 2D²/λ = 80 m. -/
theorem dish_fraunhofer : 2 * (1 : ℝ) ^ 2 / (3e8 / 12e9) = 80 := by norm_num

/-- AM radio at 1 MHz: λ/2π lies between 47.7 and 47.8 m. -/
theorem am_reactive_boundary : 47.7 * (2 * Real.pi) < (3e8 / 1e6 : ℝ) ∧ (3e8 / 1e6 : ℝ) < 47.8 * (2 * Real.pi) := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  constructor <;> nlinarith

/-- Wi-Fi at 2.4 GHz: λ = 12.5 cm; Qi charging at 100 kHz: λ = 3 km. -/
theorem wavelengths : (3e8 : ℝ) / 2.4e9 = 0.125 ∧ (3e8 : ℝ) / 1e5 = 3000 := by norm_num

/-- The dipole terms 1/(kr)³, 1/(kr)², 1/(kr) are equal at kr = 1; at kr = 10 the 1/(kr)³ term
    is 1/100 of the 1/(kr) term. -/
theorem dipole_terms_kr10 : (1 / (10 : ℝ) ^ 3) / (1 / 10) = 1 / 100 := by norm_num

end WikiPhysics.NearFarField
