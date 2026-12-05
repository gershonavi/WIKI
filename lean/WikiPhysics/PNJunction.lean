import WikiPhysics.Basic

/-!
# P–n junction (צומת PN)

Silicon at 300 K, kT/q = 0.025852 V, ε = 11.7 ε₀ = 1.0359·10⁻¹² F/cm, q = 1.602176634·10⁻¹⁹ C.
* Mass action: n = 10¹⁶ cm⁻³ with nᵢ = 10¹⁰ gives p = 10⁴ cm⁻³.
* One-sided junction N_A = 10¹⁷, N_D = 10¹⁵, V_bi = 0.714 V: depletion width
  W² = 2εV_bi(N_A + N_D)/(q N_A N_D), W ∈ (0.965, 0.967) µm; x_p/x_n = N_D/N_A = 1/100.
* Reverse bias −10 V widens W by √(10.714/0.714) ∈ (3.87, 3.88).
* Saturation current density J_s = q nᵢ² (D_n/(L_n N_A) + D_p/(L_p N_D)) with D_n = 20.68, L_n = 45.48 µm,
  D_p = 11.89, L_p = 34.48 µm: J_s ∈ (5.5, 5.7)·10⁻¹¹ A/cm²; more than 98 % is hole injection into the lightly
  doped side.
* Avalanche estimate V_B = ε E_c²/(2 q N_D) with E_c = 3·10⁵ V/cm, N_D = 10¹⁵: between 290 and 292 V.
* Silicon nᵢ(300 K) = (1.00 ± 0.03)·10¹⁰ cm⁻³ (Sproul & Green 1991): the old textbook value 1.45·10¹⁰ is
  excluded; using it would overestimate saturation currents by (1.45)² ∈ (2.10, 2.11).
-/

namespace WikiPhysics.PNJunction

theorem mass_action : ((1e10 : ℝ)) ^ 2 / 1e16 = 1e4 := by norm_num

theorem depletion_width (w : ℝ) (hw : 0 < w)
    (h : w ^ 2 = 2 * (11.7 * 8.8541878128e-14) * 0.714 * (1e17 + 1e15) / (1.602176634e-19 * 1e17 * 1e15)) :
    0.965e-4 < w ∧ w < 0.967e-4 := by
  constructor
  · by_contra hn; push_neg at hn
    have := pow_le_pow_left₀ hw.le hn 2
    rw [h] at this; norm_num at this
  · by_contra hn; push_neg at hn
    have := pow_le_pow_left₀ (by norm_num) hn 2
    rw [h] at this; norm_num at this

theorem charge_balance : (1e15 : ℝ) / 1e17 = 1 / 100 := by norm_num

theorem reverse_widening : 3.87 < Real.sqrt (10.714 / 0.714) ∧ Real.sqrt (10.714 / 0.714) < 3.88 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

noncomputable def Js : ℝ := 1.602176634e-19 * (1e10) ^ 2 * (20.68 / (45.48e-4 * 1e17) + 11.89 / (34.48e-4 * 1e15))

theorem saturation_current : 5.5e-11 < Js ∧ Js < 5.7e-11 := by unfold Js; constructor <;> norm_num

theorem hole_injection_dominates :
    (0.98 : ℝ) < (11.89 / (34.48e-4 * 1e15)) / (20.68 / (45.48e-4 * 1e17) + 11.89 / (34.48e-4 * 1e15)) := by
  norm_num

theorem avalanche_estimate :
    (290 : ℝ) < 11.7 * 8.8541878128e-14 * (3e5) ^ 2 / (2 * 1.602176634e-19 * 1e15) ∧
    11.7 * 8.8541878128e-14 * (3e5) ^ 2 / (2 * 1.602176634e-19 * 1e15) < (292 : ℝ) := by norm_num

axiom ni_Si : ℝ
axiom ni_Si_bar : (pm 1.00e10 0.03e10).mem ni_Si

theorem old_textbook_ni_excluded : ¬ (pm 1.00e10 0.03e10).mem 1.45e10 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem saturation_overestimate : (2.10 : ℝ) < 1.45 ^ 2 ∧ (1.45 : ℝ) ^ 2 < 2.11 := by norm_num

end WikiPhysics.PNJunction
