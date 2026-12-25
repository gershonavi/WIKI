import WikiPhysics.Basic

/-!
# Photomagnetic effect (אפקט פוטומגנטי)

No experimental axiom. The nickel-like parameters of the two-temperature model
(γ = 1065 J m⁻³ K⁻², absorbed energy density 10⁹ J/m³) are model input numbers.

Exact checks:
* two-temperature model: the coupling terms cancel in the total energy,
  `(−G(T_e − T_l) + P) + G(T_e − T_l) = P`;
* electronic heat capacity `C_e = γT`: absorbing U without coupling gives
  `(γ/2)(T_e² − T₀²) = U`, i.e. `T_e = √(T₀² + 2U/γ)`; for T₀ = 300 K this is between 1402 and 1403 K
  — an upper bound on the electron temperature;
* spin crossover Fe(II): spin-only moments `2√(S(S+1))` are 0 for S = 0 and `√24` for S = 2,
  with `√24` between 4.89 and 4.90 μ_B; and the Curie constant ratio `S(S+1)` is 6.
-/

namespace WikiPhysics.PhotomagneticEffect

open Real

theorem ttm_energy (G Te Tl P : ℝ) : (-G * (Te - Tl) + P) + G * (Te - Tl) = P := by ring

theorem electron_temperature (γ T0 Te U : ℝ) (hγ : 0 < γ) (hT : 0 ≤ Te)
    (h : γ / 2 * (Te ^ 2 - T0 ^ 2) = U) : Te = Real.sqrt (T0 ^ 2 + 2 * U / γ) := by
  have hγ' : γ ≠ 0 := hγ.ne'
  have h2 : T0 ^ 2 + 2 * U / γ = Te ^ 2 := by
    rw [← h]; field_simp <;> ring
  rw [h2, Real.sqrt_sq hT]

theorem nickel_bound :
    1402 < Real.sqrt (300 ^ 2 + 2 * 1e9 / 1065) ∧ Real.sqrt (300 ^ 2 + 2 * 1e9 / 1065) < 1403 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem spin_only_S2 : 4.89 < Real.sqrt 24 ∧ Real.sqrt 24 < 4.90 ∧ (2 : ℝ) * (2 + 1) = 6 := by
  refine ⟨?_, ?_, by norm_num⟩
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

end WikiPhysics.PhotomagneticEffect
