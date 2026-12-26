import WikiPhysics.Basic

/-!
# Gauge invariance (אינווריאנטיות כיול)

* **Measured value (axiom).** The photon mass: the Particle Data Group upper limit is
  `m_γ < 1 × 10⁻¹⁸ eV`; the axiom is `0 ≤ m_γ ≤ 10⁻¹⁸ eV` (value recalled from memory of the
  PDG tables). Gauge invariance predicts `m_γ = 0`.
  `massless_photon_within_error_bar`: the prediction 0 lies in the bar.
  `proca_range_exceeds_AU`: if the photon had a mass inside the bar, the Proca (Yukawa)
  range `ħc/(m_γ c²)` would exceed `1.97 × 10¹¹ m`, more than 1 astronomical unit
  (1.496 × 10¹¹ m), using `ħc = 1.97327 × 10⁻⁷ eV·m`.
* **Exact algebra and calculus.**
  - `symmetric_minus_landau`: `∂_x(Bxy/2) = By/2` and `∂_y(Bxy/2) = Bx/2`, so the symmetric
    and Landau gauges differ by the gradient of `χ = Bxy/2`;
  - `curl_symmetric`, `curl_landau`: both give `∂_x A_y − ∂_y A_x = B`;
  - `covariant_derivative_shift`: in one dimension, with `ψ' = Eψ` (`E = e^{iqχ}`,
    `E' = i q χ' E`) and `A' = A + χ'`, `(ψ')' − i q A' ψ' = E (ψ' − i q A ψ)` (as an identity
    in `ℂ`), so the minimally coupled Schrödinger equation is gauge covariant;
  - `dof_count`: `4 − 1 − 1 = 2` photon polarizations.
* **Numbers.** Flux quantum `h/e ∈ (4.1356, 4.1357) × 10⁻¹⁵ Wb` and `h/2e`; the
  Aharonov–Bohm phase `2π · 10⁻¹⁵/(h/e) ∈ (1.519, 1.520)` rad; the cyclotron energy per
  tesla `ħ/m_e ∈ (1.1576, 1.1578) × 10⁻⁴ eV/T` (with `ħ = h/2π`).
* **Not checked.** The Noether argument for charge conservation, the Lorenz-gauge wave
  equations, the Yang–Mills construction, and the history.
-/

namespace WikiPhysics.GaugeInvariance
open WikiPhysics Real

noncomputable section

/-! ## Two gauges for a uniform magnetic field -/

theorem symmetric_minus_landau (B x y : ℝ) :
    HasDerivAt (fun x => B * x * y / 2) (B * y / 2) x ∧
    HasDerivAt (fun y => B * x * y / 2) (B * x / 2) y := by
  constructor
  · have h := (((hasDerivAt_id' x).const_mul B).mul_const y).div_const 2
    convert h using 1; ring
  · have h := ((hasDerivAt_id' y).const_mul (B * x)).div_const 2
    convert h using 1; ring

theorem curl_symmetric (B x y : ℝ) :
    HasDerivAt (fun x => B * x / 2) (B / 2) x ∧ HasDerivAt (fun y => -B * y / 2) (-B / 2) y ∧
    B / 2 - (-B / 2) = B := by
  refine ⟨?_, ?_, by ring⟩
  · have h := ((hasDerivAt_id' x).const_mul B).div_const 2
    convert h using 1; ring
  · have h := ((hasDerivAt_id' y).const_mul (-B)).div_const 2
    convert h using 1; ring

theorem curl_landau (B y : ℝ) :
    HasDerivAt (fun y => -B * y) (-B) y ∧ (0 : ℝ) - (-B) = B := by
  refine ⟨?_, by ring⟩
  have h := (hasDerivAt_id' y).const_mul (-B)
  convert h using 1; ring

/-! ## Gauge covariance of the Schrödinger equation -/

theorem covariant_derivative_shift (q χ' A ψ ψ' E : ℂ) :
    (Complex.I * q * χ' * E * ψ + E * ψ') - Complex.I * q * (A + χ') * (E * ψ)
      = E * (ψ' - Complex.I * q * A * ψ) := by ring

theorem dof_count : (4 : ℕ) - 1 - 1 = 2 := by norm_num

/-! ## Flux quantum and the Aharonov–Bohm phase -/

theorem flux_quantum : (4.1356e-15 : ℝ) < h / e ∧ h / e < 4.1357e-15 := by
  have hh : h = 6.62607015e-34 := rfl
  have he : e = 1.602176634e-19 := rfl
  rw [hh, he]; constructor <;> norm_num

theorem flux_quantum_pair : (2.0678e-15 : ℝ) < h / (2 * e) ∧ h / (2 * e) < 2.0679e-15 := by
  have hh : h = 6.62607015e-34 := rfl
  have he : e = 1.602176634e-19 := rfl
  rw [hh, he]; constructor <;> norm_num

theorem ab_phase : (1.519 : ℝ) < 2 * π * 1e-15 / (h / e) ∧ 2 * π * 1e-15 / (h / e) < 1.520 := by
  have hh : h = 6.62607015e-34 := rfl
  have he : e = 1.602176634e-19 := rfl
  have h1 := pi_gt_d4; have h2 := pi_lt_d4
  rw [hh, he]
  have hp : (0 : ℝ) < 6.62607015e-34 / 1.602176634e-19 := by norm_num
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem cyclotron_per_tesla :
    (1.1576e-4 : ℝ) < h / (2 * π) / m_e ∧ h / (2 * π) / m_e < 1.1578e-4 := by
  obtain ⟨b1, b2⟩ := m_e_bar
  have hh : h = 6.62607015e-34 := rfl
  have h1 := pi_gt_d4; have h2 := pi_lt_d4
  have hm : 0 < m_e := by linarith
  have hp : 0 < 2 * π := by positivity
  rw [hh, div_div]
  have hd : 0 < 2 * π * m_e := by positivity
  constructor
  · rw [lt_div_iff₀ hd]; nlinarith [mul_le_mul_of_nonneg_left b2 hp.le]
  · rw [div_lt_iff₀ hd]; nlinarith [mul_le_mul_of_nonneg_left b1 hp.le]

/-! ## The photon mass -/

/-- Photon mass, eV. -/
axiom m_gamma : ℝ
/-- PDG upper limit: `0 ≤ m_γ ≤ 10⁻¹⁸ eV`. -/
axiom m_gamma_bar : (⟨0, 1e-18⟩ : Bar).mem m_gamma

theorem massless_photon_within_error_bar : (⟨0, 1e-18⟩ : Bar).mem 0 := by
  show (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1e-18
  constructor <;> norm_num

theorem proca_range_exceeds_AU (hpos : 0 < m_gamma) :
    1.97e11 < 1.97327e-7 / m_gamma ∧ (1.496e11 : ℝ) < 1.97327e-7 / m_gamma := by
  obtain ⟨_, h2⟩ := m_gamma_bar
  have h2' : m_gamma ≤ 1e-18 := h2
  have k : (1.97e11 : ℝ) < 1.97327e-7 / m_gamma := by
    rw [lt_div_iff₀ hpos]; nlinarith
  exact ⟨k, by linarith⟩

end

end WikiPhysics.GaugeInvariance
