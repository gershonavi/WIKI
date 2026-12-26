import WikiPhysics.Basic

/-!
# Polarizability (קיטוביות)

Checks of the worked examples of the article. No experimental axiom: the examples are
conversions and model formulas; the input values (`ε₀ = 8.8541878188 × 10⁻¹²`, the hydrogen
polarizability volume `0.667 Å³`, the water dipole `1.8546 D`, `1 D = 3.33564 × 10⁻³⁰ C m`)
are quoted constants, our inputs.

* **Induced-dipole energy**: `W(E) = ½αE²` has `dW/dE = αE = p` (`HasDerivAt`), so the work done
  in polarising is `½αE²` and the energy of the induced dipole is `−½αE²`.
* **Unit conversion** `α = 4πε₀ α'`: for hydrogen, between `7.42 × 10⁻⁴¹` and `7.43 × 10⁻⁴¹ C m²/V`.
* **Orientational (Langevin–Debye) polarizability** `p²/(3k_BT)` of water at 300 K: between
  `3.07 × 10⁻³⁹` and `3.09 × 10⁻³⁹ C m²/V`.
* **Small-field condition**: `pE/(k_BT)` for `E = 10⁵ V/m` is below `2 × 10⁻⁴`, justifying the
  linear expansion `⟨cos θ⟩ ≈ pE/(3k_BT)`.
* **Debye equation** is linear in `1/T`: `A + B/T` evaluated at two temperatures recovers
  `B` from the slope (symbolic).
-/

namespace WikiPhysics.Polarizability

open WikiPhysics Real

theorem induced_energy (α E : ℝ) : HasDerivAt (fun E => α * E ^ 2 / 2) (α * E) E := by
  have := ((hasDerivAt_pow 2 E).const_mul α).div_const 2
  convert this using 1
  first | (push_cast; ring) | (simp; ring) | ring

noncomputable def fourPiEps0 : ℝ := 4 * π * 8.8541878188e-12

theorem hydrogen_alpha : 7.42e-41 < fourPiEps0 * 0.667e-30 ∧ fourPiEps0 * 0.667e-30 < 7.43e-41 := by
  have p1 := pi_gt_d4; have p2 := pi_lt_d4
  unfold fourPiEps0
  constructor <;> nlinarith

/-- Water dipole moment in C m. -/
def pWater : ℝ := 1.8546 * 3.33564e-30

theorem orientational : 3.07e-39 < pWater ^ 2 / (3 * kB * 300) ∧ pWater ^ 2 / (3 * kB * 300) < 3.09e-39 := by
  unfold pWater kB; constructor <;> norm_num

theorem small_field : pWater * 1e5 / (kB * 300) < 2e-4 := by
  unfold pWater kB; norm_num

theorem debye_slope (A B T₁ T₂ : ℝ) (h₁ : T₁ ≠ 0) (h₂ : T₂ ≠ 0) (h : 1 / T₁ - 1 / T₂ ≠ 0) :
    ((A + B / T₁) - (A + B / T₂)) / (1 / T₁ - 1 / T₂) = B := by
  rw [show (A + B / T₁) - (A + B / T₂) = B * (1 / T₁ - 1 / T₂) by ring, mul_div_assoc, div_self h, mul_one]

end WikiPhysics.Polarizability
