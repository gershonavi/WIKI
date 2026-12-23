import WikiPhysics.Basic

/-!
# Affleck–Dine mechanism — baryon number of a rotating condensate and the observed asymmetry

* Experimental axiom: Planck 2018 baryon density, Ω_b h² = 0.02237 ± 0.00015.
* Propagated bar: the baryon-to-photon ratio η = 273.9·10⁻¹⁰ Ω_b h² (the factor follows from the
  CMB photon density at T₀ = 2.7255 K and the proton mass; taken as given here) lies in
  [6.08, 6.17]·10⁻¹⁰. This propagates the axiom's bar; it does not test the AD mechanism, which
  can produce a wide range of η depending on unknown parameters.
* Excluded: a baryon-symmetric universe, or any η below 10⁻¹² (far above typical estimates of
  Standard-Model CP violation in electroweak baryogenesis), is outside the bar.
* Theory (algebra): writing the condensate φ = r e^{iθ} = x + i y, the baryon-number density
  n = x ẏ − y ẋ equals r² θ̇: baryon number is angular momentum in field space.
  The A-term ∝ cos 4θ makes the final asymmetry ∝ sin 4θ₀, maximal at θ₀ = π/8.
-/

namespace WikiPhysics.AffleckDine

def planckOmegaB : Bar := ⟨0.02237 - 0.00015, 0.02237 + 0.00015⟩

axiom omegaBh2 : ℝ
axiom omegaB_measured : planckOmegaB.mem omegaBh2

theorem eta_bar (x : ℝ) (hx : planckOmegaB.mem x) :
    (6.08e-10 : ℝ) ≤ 273.9e-10 * x ∧ 273.9e-10 * x ≤ (6.17e-10 : ℝ) := by
  obtain ⟨h1, h2⟩ := hx
  have h1' : (0.02237 - 0.00015 : ℝ) ≤ x := h1
  have h2' : x ≤ (0.02237 + 0.00015 : ℝ) := h2
  constructor <;> nlinarith

theorem measured_eta :
    (6.08e-10 : ℝ) ≤ 273.9e-10 * omegaBh2 ∧ 273.9e-10 * omegaBh2 ≤ (6.17e-10 : ℝ) :=
  eta_bar _ omegaB_measured

theorem tiny_asymmetry_excluded : ¬ (273.9e-10 * omegaBh2 < (1e-12 : ℝ)) := by
  have := measured_eta.1
  linarith

/-- n = x ẏ − y ẋ = r² θ̇ for x = r cos θ, y = r sin θ. -/
theorem baryon_number_is_angular_momentum (r θ rdot θdot : ℝ) :
    (r * Real.cos θ) * (rdot * Real.sin θ + r * Real.cos θ * θdot)
      - (r * Real.sin θ) * (rdot * Real.cos θ - r * Real.sin θ * θdot) = r ^ 2 * θdot := by
  have h := Real.cos_sq_add_sin_sq θ
  have : r ^ 2 * θdot * (Real.cos θ ^ 2 + Real.sin θ ^ 2) = r ^ 2 * θdot := by rw [h, mul_one]
  nlinarith [this]

theorem best_phase : Real.sin (4 * (Real.pi / 8)) = 1 := by
  have : 4 * (Real.pi / 8) = Real.pi / 2 := by ring
  rw [this, Real.sin_pi_div_two]

theorem dark_to_baryon : (5.3 : ℝ) ≤ 0.1200 / 0.02237 ∧ (0.1200 / 0.02237 : ℝ) ≤ 5.4 := by
  constructor <;> norm_num

end WikiPhysics.AffleckDine
