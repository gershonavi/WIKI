import WikiPhysics.Basic

/-!
# James Dewar — radiation, the heat leak of the vacuum flask

* Experimental axiom: σ = (5.66967 ± 0.00076) × 10⁻⁸ W m⁻² K⁻⁴ (Quinn & Martin, Phil. Trans. R. Soc. A 316, 85 (1985)).
* Theory: σ = 2π⁵k⁴/(15h³c²) = 5.670374 × 10⁻⁸ — inside.
* Excluded: Wien's law integrated (σ·90/π⁴ ≈ 5.239 × 10⁻⁸).
* Worked numbers: radiative leak through a silvered flask, liquid-nitrogen boil-off, van der Waals inversion
  temperature of hydrogen.
-/

namespace WikiPhysics.JamesDewar

axiom sigma : ℝ
axiom sigma_measured : (pm 5.66967e-8 0.00076e-8).mem sigma

theorem planck_within_error_bar : (pm 5.66967e-8 0.00076e-8).mem 5.670374419e-8 := by
  constructor <;> norm_num

theorem wien_excluded : ¬ (pm 5.66967e-8 0.00076e-8).mem 5.2391e-8 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- σ(293⁴ − 77⁴): 415.9 W/m² for black walls; /99 for ε = 0.02 on both walls → 4.20 W/m². -/
theorem flask : (415.8 : ℝ) < 5.670374419e-8 * (293 ^ 4 - 77 ^ 4) ∧ (5.670374419e-8 * (293 ^ 4 - 77 ^ 4) : ℝ) < 416.0 ∧
    (1 / 0.02 + 1 / 0.02 - 1 : ℝ) = 99 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- 0.05 m² at 4.201 W/m², latent heat 199 kJ/kg: about 91 g of liquid nitrogen per day. -/
theorem boil_off : (0.091 : ℝ) < 4.201 * 0.05 / 199e3 * 86400 ∧ (4.201 * 0.05 / 199e3 * 86400 : ℝ) < 0.092 := by
  constructor <;> norm_num

/-- van der Waals inversion temperature of H₂: 2a/(Rb) ≈ 224 K. -/
theorem inversion : (223 : ℝ) < 2 * 0.02476 / (8.3145 * 2.661e-5) ∧ (2 * 0.02476 / (8.3145 * 2.661e-5) : ℝ) < 224 := by
  constructor <;> norm_num

end WikiPhysics.JamesDewar
