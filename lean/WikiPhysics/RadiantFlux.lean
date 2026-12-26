import WikiPhysics.Basic

/-!
# Radiant flux (שטף קרינה)

* **Measured values (axioms; the bars are ours).**
  - `TSI`: the total solar irradiance at 1 au, `1361 ± 1 W/m²` (our bar; it covers the
    satellite value of about 1360.8 W/m² of the 2008–2011 solar minimum).
  - `OLR`: the global-mean outgoing longwave flux of the Earth from satellite budgets,
    "about 240 W/m²", as the interval `[236, 243] W/m²` (our bar).
* **Theory vs experiment.**
  - `energy_balance_within_error_bar`: radiative equilibrium with Bond albedo 0.30,
    `OLR = (1 − 0.30) S/4`, gives a value in `(237.9, 238.4) W/m²` for every `S` in the TSI bar,
    inside the OLR bar.
  - `no_albedo_outside_error_bar`: a black Earth (`OLR = S/4 > 339 W/m²`) is excluded.
* **Exact calculus.** `wavelength_freq_deriv`: `d(c/λ)/dλ = −c/λ²` (the Jacobian that converts
  spectral flux per frequency into spectral flux per wavelength); `lambert_antideriv` and
  `lambert_integral`: `sin²θ/2` is an antiderivative of `sin θ cos θ`, and `2π · (1/2) = π`
  (the factor in `Φ = π L A`); `cos_sq_average`: `cos² x = (1 + cos 2x)/2`.
* **Numbers.** The Stefan–Boltzmann constant `2π⁵k⁴/(15h³c²) ∈ (5.6703, 5.6705) × 10⁻⁸` from the exact
  SI constants; the effective temperature: `σ·254⁴ < 238 < σ·255⁴`; the solar luminosity
  `4π (1 au)² S ∈ (3.82, 3.84) × 10²⁶ W`; the laser irradiance `5 mW/(π (0.5 mm)²) ∈ (6366, 6367) W/m²`;
  the photon rate `Φ λ/(hc) ∈ (1.339, 1.340) × 10¹⁶ s⁻¹`; the photodiode responsivity
  `0.8 · 800 nm · e/(hc) ∈ (0.516, 0.517) A/W`; `1 sfu = 10⁴ Jy`.
* **Not checked.** The Planck integral `∫x³/(eˣ − 1) = π⁴/15`, the value 0.30 of the albedo, the
  CIE `V(λ)` values and the solar radius and temperature.
-/

namespace WikiPhysics.RadiantFlux
open WikiPhysics

noncomputable section

/-- Total solar irradiance at 1 au (W/m²). -/
axiom TSI : ℝ
/-- `1361 ± 1` (our bar). -/
axiom TSI_bar : (pm 1361 1).mem TSI

/-- Global-mean outgoing longwave radiation (W/m²). -/
axiom OLR : ℝ
/-- "About 240": `[236, 243]` (our bar). -/
axiom OLR_bar : (⟨236, 243⟩ : Bar).mem OLR

theorem energy_balance_within_error_bar :
    237.9 < (1 - 0.30) * TSI / 4 ∧ (1 - 0.30) * TSI / 4 < 238.4 ∧
      (⟨236, 243⟩ : Bar).mem ((1 - 0.30) * TSI / 4) := by
  obtain ⟨a, b⟩ := TSI_bar
  simp only [pm] at a b
  refine ⟨by linarith, by linarith, ?_⟩
  show (236 : ℝ) ≤ _ ∧ _ ≤ (243 : ℝ)
  constructor <;> linarith

theorem no_albedo_outside_error_bar : ¬ (⟨236, 243⟩ : Bar).mem (TSI / 4) := by
  obtain ⟨a, _⟩ := TSI_bar
  simp only [pm] at a
  rintro ⟨_, h⟩
  have h' : TSI / 4 ≤ 243 := h
  linarith

/-! ## Exact calculus -/

theorem wavelength_freq_deriv (c0 l : ℝ) (hl : l ≠ 0) :
    HasDerivAt (fun x => c0 / x) (-(c0 / l ^ 2)) l := by
  have h := (hasDerivAt_inv hl).const_mul c0
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · ring
  · filter_upwards with x
    simp [div_eq_mul_inv]

theorem lambert_antideriv (t : ℝ) :
    HasDerivAt (fun x => Real.sin x ^ 2 / 2) (Real.sin t * Real.cos t) t := by
  have h := ((Real.hasDerivAt_sin t).pow 2).div_const 2
  refine h.congr_deriv ?_
  first | (norm_num; ring) | norm_num | (simp; ring) | ring

theorem lambert_integral :
    2 * Real.pi * (Real.sin (Real.pi / 2) ^ 2 / 2 - Real.sin 0 ^ 2 / 2) = Real.pi := by
  simp only [Real.sin_pi_div_two, Real.sin_zero]
  ring

theorem cos_sq_average (x : ℝ) : Real.cos x ^ 2 = (1 + Real.cos (2 * x)) / 2 := by
  rw [Real.cos_two_mul]; ring

/-! ## Numbers -/

/-- Stefan–Boltzmann constant from the exact SI constants. -/
def sigmaSB : ℝ := 2 * Real.pi ^ 5 * kB ^ 4 / (15 * h ^ 3 * c ^ 2)

lemma pi5_bounds : (3.141592 : ℝ) ^ 5 < Real.pi ^ 5 ∧ Real.pi ^ 5 < (3.141593 : ℝ) ^ 5 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  constructor
  · exact pow_lt_pow_left₀ p1 (by norm_num) (by norm_num)
  · exact pow_lt_pow_left₀ p2 (by linarith) (by norm_num)

theorem sigma_bounds : 5.6703e-8 < sigmaSB ∧ sigmaSB < 5.6705e-8 := by
  obtain ⟨q1, q2⟩ := pi5_bounds
  unfold sigmaSB kB h c
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

theorem effective_temperature : sigmaSB * 254 ^ 4 < 238 ∧ 238 < sigmaSB * 255 ^ 4 := by
  obtain ⟨a, b⟩ := sigma_bounds
  constructor <;> nlinarith

theorem solar_luminosity :
    3.82e26 < 4 * Real.pi * (1.495978707e11) ^ 2 * TSI ∧
      4 * Real.pi * (1.495978707e11) ^ 2 * TSI < 3.84e26 := by
  obtain ⟨a, b⟩ := TSI_bar
  simp only [pm] at a b
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hpos : (0 : ℝ) < 4 * Real.pi * (1.495978707e11) ^ 2 := by positivity
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left a hpos.le, mul_le_mul_of_nonneg_left b hpos.le]

theorem laser_irradiance :
    6366 < 5e-3 / (Real.pi * (0.5e-3) ^ 2) ∧ 5e-3 / (Real.pi * (0.5e-3) ^ 2) < 6367 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hpos : (0 : ℝ) < Real.pi * (0.5e-3) ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

theorem photon_rate : 1.339e16 < 5e-3 * 532e-9 / (h * c) ∧ 5e-3 * 532e-9 / (h * c) < 1.340e16 := by
  unfold h c; constructor <;> norm_num

theorem responsivity : 0.516 < 0.8 * 800e-9 * e / (h * c) ∧ 0.8 * 800e-9 * e / (h * c) < 0.517 := by
  unfold e h c; constructor <;> norm_num

theorem sfu_jansky : (1e-22 : ℝ) = 1e4 * 1e-26 := by norm_num

end

end WikiPhysics.RadiantFlux
