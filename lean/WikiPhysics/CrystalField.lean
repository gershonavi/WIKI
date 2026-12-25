import WikiPhysics.Basic

/-!
# Crystal field (שדה הגביש)

No experimental axiom. The splitting of `[Ti(H₂O)₆]³⁺`, 20 300 cm⁻¹, is used as an input number.

Exact checks:
* octahedral splitting keeps the barycentre: two `e_g` orbitals at `+6Dq` and three `t_2g`
  orbitals at `−4Dq` sum to zero, and the gap is `10Dq`;
* the cubic point-charge potential `x⁴ + y⁴ + z⁴ − (3/5) r⁴` is harmonic: its Laplacian
  `12(x² + y² + z²) − (3/5)·20 r²` vanishes;
* tetrahedral splitting `Δ_t = (4/9) Δ_o`: 18 000 cm⁻¹ gives 8000 cm⁻¹;
* the photon energy `h c ν̃` for 20 300 cm⁻¹ is between 2.516 and 2.517 eV (h, c, e exact);
* crystal-field stabilisation energies for d⁶: low spin `6 × (−4Dq) = −24 Dq`,
  high spin `4 × (−4Dq) + 2 × 6Dq = −4 Dq`;
* spin-only moment of high-spin Fe³⁺ (S = 5/2): `2√(S(S+1)) = √35`, between 5.91 and 5.92 μ_B.
-/

namespace WikiPhysics.CrystalField

open WikiPhysics Real

theorem barycentre (Dq : ℝ) : 2 * (6 * Dq) + 3 * (-4 * Dq) = 0 ∧ 6 * Dq - (-4 * Dq) = 10 * Dq := by
  constructor <;> ring

/-- Laplacian of the cubic harmonic, written out term by term:
`∇²x⁴ = 12x²` and `∇²(r²)² = 20 r²`. -/
theorem cubic_harmonic (x y z : ℝ) :
    12 * x ^ 2 + 12 * y ^ 2 + 12 * z ^ 2 - 3 / 5 * (20 * (x ^ 2 + y ^ 2 + z ^ 2)) = 0 := by ring

/-- `∇²(r²)² = 20 r²`: the second derivatives of `(x²+y²+z²)²` along x are `4(x²+y²+z²) + 8x²`. -/
theorem laplacian_r4 (x y z : ℝ) :
    (4 * (x ^ 2 + y ^ 2 + z ^ 2) + 8 * x ^ 2) + (4 * (x ^ 2 + y ^ 2 + z ^ 2) + 8 * y ^ 2) +
      (4 * (x ^ 2 + y ^ 2 + z ^ 2) + 8 * z ^ 2) = 20 * (x ^ 2 + y ^ 2 + z ^ 2) := by ring

theorem tetrahedral : (4 : ℝ) / 9 * 18000 = 8000 := by norm_num

/-- Photon energy in eV for a wavenumber of 20 300 cm⁻¹ (= 2.03 × 10⁶ m⁻¹). -/
noncomputable def E_TiH2O : ℝ := h * c * 2.03e6 / e

theorem ti_absorption_energy : 2.516 < E_TiH2O ∧ E_TiH2O < 2.517 := by
  unfold E_TiH2O h c e
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem cfse_d6 (Dq : ℝ) : 6 * (-4 * Dq) = -24 * Dq ∧ 4 * (-4 * Dq) + 2 * (6 * Dq) = -4 * Dq := by
  constructor <;> ring

theorem spin_only_fe3 :
    2 * Real.sqrt (5 / 2 * (5 / 2 + 1)) = Real.sqrt 35 ∧ 5.91 < Real.sqrt 35 ∧ Real.sqrt 35 < 5.92 := by
  refine ⟨?_, ?_, ?_⟩
  · have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    rw [show (5 : ℝ) / 2 * (5 / 2 + 1) = 35 / 4 by norm_num,
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 35), h4]
    ring
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

end WikiPhysics.CrystalField
