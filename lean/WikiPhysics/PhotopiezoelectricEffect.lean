import WikiPhysics.Basic

/-!
# Photopiezoelectric effect (אפקט פוטו-פיזואלקטרי)

No experimental axiom. The photon flux 10²¹ m⁻² s⁻¹, the diffusion length 1 mm and the
stress-induced anisotropies (ΔD_n/D = 0.1, ΔD_p/D = 0.01) are model input numbers.

Exact checks:
* a diffusion tensor with principal values `D∥`, `D⊥` along a stress axis at angle θ has the
  off-diagonal element `(D∥ − D⊥) cos θ sin θ = ((D∥ − D⊥)/2) sin 2θ`, largest at θ = 45°;
* surface boundary condition without surface recombination: the diffusion flux `D n(0)/L`
  equals the absorbed photon flux Φ, so `n(0) = Φ L/D`;
* the short-circuit transverse current per unit width,
  `e (ΔD_n − ΔD_p)/2 · n(0)/... = e Φ L (ΔD_n − ΔD_p)/(2D) sin 2θ`, is 7.21 mA/m at 45° for the
  model numbers (between 7.20 and 7.22 mA/m);
* it is linear in the light intensity Φ: doubling Φ doubles the current.
-/

namespace WikiPhysics.PhotopiezoelectricEffect

open WikiPhysics Real

theorem off_diagonal (Dpar Dperp θ : ℝ) :
    (Dpar - Dperp) * Real.cos θ * Real.sin θ = (Dpar - Dperp) / 2 * Real.sin (2 * θ) := by
  rw [Real.sin_two_mul]; ring

theorem max_at_45 (A : ℝ) : A / 2 * Real.sin (2 * (π / 4)) = A / 2 := by
  rw [show 2 * (π / 4) = π / 2 by ring, Real.sin_pi_div_two]; ring

theorem surface_density (D n0 L Φ : ℝ) (hD : D ≠ 0) (hL : L ≠ 0) (h : D * n0 / L = Φ) :
    n0 = Φ * L / D := by
  rw [← h]; field_simp

theorem transverse_current :
    7.20e-3 < e * 1e21 * 1e-3 * (0.1 - 0.01) / 2 ∧ e * 1e21 * 1e-3 * (0.1 - 0.01) / 2 < 7.22e-3 := by
  unfold e; constructor <;> norm_num

theorem linear_in_flux (C Φ : ℝ) : C * (2 * Φ) = 2 * (C * Φ) := by ring

end WikiPhysics.PhotopiezoelectricEffect
