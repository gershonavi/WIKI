import WikiPhysics.Basic

/-!
# התגבשות — classical nucleation theory and a solubility balance

* `ΔG(r) = −(4/3)π r³ g + 4π r² γ` has derivative `−4π r² g + 8π r γ`, which vanishes at
  `r* = 2γ/g`; there `ΔG* = 16π γ³/(3 g²)`.
* Heterogeneous factor `f(θ) = (2 + cos θ)(1 − cos θ)²/4`: `f(0) = 0`, `f(π/2) = 1/2`, `f(π) = 1`.
* Glauber salt: 100 g of solution saturated at 30 °C (29 % Na₂SO₄), cooled to 0 °C
  (4.9 g per 100 g water), deposits about 61.7 g of Na₂SO₄·10H₂O — more than twice the dissolved
  sulfate mass, because the crystals take water with them.
* Ice: `ΔS_fus = ΔH_fus/T_m = 6010/273.15 ≈ 22.0 J mol⁻¹ K⁻¹`.
-/

namespace WikiPhysics.Crystallization
open WikiPhysics

/-- Free energy of a spherical cluster. -/
noncomputable def dG (g γ r : ℝ) : ℝ := -(4 / 3) * Real.pi * r ^ 3 * g + 4 * Real.pi * r ^ 2 * γ

theorem dG_deriv (g γ r : ℝ) :
    HasDerivAt (dG g γ) (-4 * Real.pi * r ^ 2 * g + 8 * Real.pi * r * γ) r := by
  have h1 := ((hasDerivAt_pow 3 r).const_mul (-(4 / 3) * Real.pi)).mul_const g
  have h2 := ((hasDerivAt_pow 2 r).const_mul (4 * Real.pi)).mul_const γ
  have h := h1.add h2
  unfold dG
  exact h.congr_deriv (by push_cast; ring)

/-- The derivative vanishes at the critical radius `r* = 2γ/g`. -/
theorem critical_radius (g γ : ℝ) (hg : g ≠ 0) :
    -4 * Real.pi * (2 * γ / g) ^ 2 * g + 8 * Real.pi * (2 * γ / g) * γ = 0 := by
  field_simp <;> ring

/-- Height of the barrier. -/
theorem barrier (g γ : ℝ) (hg : g ≠ 0) :
    dG g γ (2 * γ / g) = 16 * Real.pi * γ ^ 3 / (3 * g ^ 2) := by
  unfold dG; field_simp <;> ring

/-- Heterogeneous-nucleation factor. -/
noncomputable def fHet (θ : ℝ) : ℝ := (2 + Real.cos θ) * (1 - Real.cos θ) ^ 2 / 4

theorem fHet_zero : fHet 0 = 0 := by norm_num [fHet]
theorem fHet_right : fHet (Real.pi / 2) = 1 / 2 := by norm_num [fHet]
theorem fHet_pi : fHet Real.pi = 1 := by norm_num [fHet]

/-- Glauber salt balance: `x` grams of decahydrate (44.08 % Na₂SO₄) precipitate from 100 g of
solution (29 g sulfate, 71 g water) so that the rest is saturated at 0 °C (4.9 g / 100 g water):
`29 − 0.4408 x = 0.049 (71 − 0.5592 x)`. The solution lies between 61.6 and 61.8 g. -/
theorem glauber (x : ℝ) (hx : 29 - 0.4408 * x = 0.049 * (71 - 0.5592 * x)) :
    61.6 < x ∧ x < 61.8 := by
  constructor <;> nlinarith

/-- Mass fraction of Na₂SO₄ in the decahydrate: `142.04 / 322.20`. -/
theorem decahydrate_fraction : (0.4408 : ℝ) < 142.04 / 322.20 ∧ 142.04 / 322.20 < (0.4409 : ℝ) := by
  constructor <;> norm_num

/-- Entropy of fusion of ice. -/
theorem ice_entropy : (22.0 : ℝ) < 6010 / 273.15 ∧ 6010 / 273.15 < (22.01 : ℝ) := by
  constructor <;> norm_num

end WikiPhysics.Crystallization
