import WikiPhysics.Basic

/-!
# Anisotropic magnetoresistance (התנגדות מגנטית אנאיזוטרופית)

No experimental axiom. The AMR ratio 2.5 %, resistivity 2.2 × 10⁻⁷ Ω m and strip dimensions are
illustrative input numbers for a permalloy film.

Exact checks:
* the resistivity tensor of a single-domain ferromagnet, `E = ρ⊥ j + (ρ∥ − ρ⊥)(m·j) m` with
  `m = (cos θ, sin θ)` and `j = (j, 0)`, gives `E_x = (ρ⊥ + Δρ cos²θ) j` and
  `E_y = (Δρ/2) sin 2θ · j` (planar Hall effect);
* barber-pole bias: `cos²(π/4 + φ) = (1 − sin 2φ)/2`, linear in φ near φ = 0;
* Stoner–Wohlfarth hard-axis response: with `sin φ = h`, `cos²φ = 1 − h²`;
* two-current model: `γ(α − 1) = 0.02` for `γ = 0.01`, `α = 3`;
* strip resistance `ρL/(wt) = 110 Ω`, and planar Hall voltage `(Δρ/2) I/t = 0.1375 mV` at 45°.
-/

namespace WikiPhysics.AnisotropicMagnetoresistance

open Real

theorem amr_tensor (ρperp Δρ j θ : ℝ) :
    ρperp * j + Δρ * (Real.cos θ * j) * Real.cos θ = (ρperp + Δρ * Real.cos θ ^ 2) * j ∧
      0 + Δρ * (Real.cos θ * j) * Real.sin θ = Δρ / 2 * Real.sin (2 * θ) * j := by
  constructor
  · ring
  · rw [Real.sin_two_mul]; ring

theorem barber_pole (φ : ℝ) : Real.cos (π / 4 + φ) ^ 2 = (1 - Real.sin (2 * φ)) / 2 := by
  have h1 : Real.cos (π / 4 + φ) ^ 2 = (1 + Real.cos (2 * (π / 4 + φ))) / 2 := by
    rw [Real.cos_sq]; ring
  have h2 : Real.cos (2 * (π / 4 + φ)) = -Real.sin (2 * φ) := by
    rw [show 2 * (π / 4 + φ) = 2 * φ + π / 2 by ring, Real.cos_add_pi_div_two]
  rw [h1, h2]; ring

theorem stoner_wohlfarth (φ h : ℝ) (hs : Real.sin φ = h) : Real.cos φ ^ 2 = 1 - h ^ 2 := by
  rw [← hs, Real.cos_sq']

theorem two_current_model : (0.01 : ℝ) * (3 - 1) = 0.02 := by norm_num

theorem strip_resistance : (2.2e-7 : ℝ) * 100e-6 / (10e-6 * 20e-9) = 110 := by norm_num

theorem planar_hall_voltage : (0.025 : ℝ) * 2.2e-7 / 2 * (1e-3 / 20e-9) = 0.1375e-3 := by norm_num

end WikiPhysics.AnisotropicMagnetoresistance
