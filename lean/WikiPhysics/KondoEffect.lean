import WikiPhysics.Basic

/-!
# Kondo effect — אפקט קונדו

Checks of the derivations and worked numbers in the article.

* `scaling_solution`: g(ℓ) = g₀/(1 − g₀ℓ) solves the poor-man's-scaling equation dg/dℓ = g²
  (ℓ = ln(D₀/D)), wherever 1 − g₀ℓ ≠ 0.
* `scaling_pole`: the denominator vanishes at ℓ = 1/g₀, i.e. D = D₀ e^{−1/g₀} = k_B T_K.
* `haldane_exponent`: with ρJ = 8Δ/(πU), the exponent −1/(ρJ) equals −πU/(8Δ).
* `tk_example`: for g₀ = 1/4 and D₀ = 1 eV, T_K = e⁻⁴ eV / k_B lies between 212 and 213 K.
* `resistance_minimum`: if T⁵ = b/(5a) (T > 0, a ≠ 0) then d/dT (aT⁵ − b ln T) = 5aT⁴ − b/T = 0.
* `tmin_example`: b/(5a) = 5·10⁶ K⁵ for b = 0.05, a = 2·10⁻⁹, and 21.86⁵ < 5·10⁶ < 21.87⁵;
  `tmin_scaling`: 1.1486⁵ < 2 < 1.1487⁵, so doubling the impurity term raises T_min by 2^{1/5} ≈ 1.149.
* `unitary_conductance`: 2e²/h is between 7.7480·10⁻⁵ and 7.7481·10⁻⁵ S, i.e. 12 906–12 907 Ω.
* `screening_cloud`: ħv_F/(k_B T_K) = h v_F/(2π k_B T_K) for v_F = 1.57·10⁶ m/s and T_K = 54 K lies
  between 0.2220 and 0.2221 µm.

No experimental axiom: the coupling, bandwidth, resistivity coefficients and v_F are illustrative or
nominal values; T_K = 54 K is used as an input (its measurement is checked in AndersonImpurityModel).
-/

namespace WikiPhysics.KondoEffect

noncomputable section

open Real

theorem scaling_solution (g0 l : ℝ) (hne : 1 - g0 * l ≠ 0) :
    HasDerivAt (fun x => g0 / (1 - g0 * x)) ((g0 / (1 - g0 * l)) ^ 2) l := by
  have h1 : HasDerivAt (fun x => 1 - g0 * x) (-g0) l := by
    have := ((hasDerivAt_id l).const_mul g0).const_sub 1
    simpa using this
  have h2 := (hasDerivAt_const l g0).div h1 hne
  convert h2 using 1
  first | (field_simp; ring) | field_simp | ring

theorem scaling_pole (g0 : ℝ) (hg : g0 ≠ 0) : 1 - g0 * (1 / g0) = 0 := by
  rw [mul_one_div_cancel hg]; ring

theorem haldane_exponent (Δ U : ℝ) (hΔ : Δ ≠ 0) (hU : U ≠ 0) :
    -1 / (8 * Δ / (π * U)) = -(π * U) / (8 * Δ) := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  first | (field_simp; ring) | field_simp | ring

theorem exp4_bounds : (54.598 : ℝ) < Real.exp 4 ∧ Real.exp 4 < 54.599 := by
  have h : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  have e1 := Real.exp_one_gt_d9
  have e2 := Real.exp_one_lt_d9
  rw [h]
  constructor
  · have : (2.7182818283 : ℝ) ^ 4 < Real.exp 1 ^ 4 := by
      apply pow_lt_pow_left₀ e1 (by norm_num) (by norm_num)
    linarith [show (54.598 : ℝ) < 2.7182818283 ^ 4 by norm_num]
  · have : Real.exp 1 ^ 4 < (2.7182818286 : ℝ) ^ 4 := by
      apply pow_lt_pow_left₀ e2 (by positivity) (by norm_num)
    linarith [show (2.7182818286 : ℝ) ^ 4 < 54.599 by norm_num]

theorem tk_example : (212 : ℝ) < e / (kB * Real.exp 4) ∧ e / (kB * Real.exp 4) < 213 := by
  obtain ⟨x1, x2⟩ := exp4_bounds
  have hk : (0 : ℝ) < kB := by unfold kB; norm_num
  have hd : (0 : ℝ) < kB * Real.exp 4 := by positivity
  constructor
  · rw [lt_div_iff₀ hd]; unfold kB e; nlinarith
  · rw [div_lt_iff₀ hd]; unfold kB e; nlinarith

theorem resistance_minimum (a b T : ℝ) (hT : 0 < T) (ha : a ≠ 0) (h5 : T ^ 5 = b / (5 * a)) :
    5 * a * T ^ 4 - b / T = 0 := by
  have hT0 : T ≠ 0 := hT.ne'
  have hb : b = 5 * a * T ^ 5 := by
    rw [h5]; first | (field_simp; ring) | field_simp
  rw [hb]
  first | (field_simp; ring) | field_simp

theorem tmin_example :
    (0.05 : ℝ) / (5 * 2e-9) = 5e6 ∧ (21.86 : ℝ) ^ 5 < 5e6 ∧ (5e6 : ℝ) < 21.87 ^ 5 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem tmin_scaling : (1.1486 : ℝ) ^ 5 < 2 ∧ (2 : ℝ) < 1.1487 ^ 5 := by
  constructor <;> norm_num

theorem unitary_conductance :
    (7.7480e-5 : ℝ) < 2 * e ^ 2 / h ∧ 2 * e ^ 2 / h < 7.7481e-5 ∧
      (12906 : ℝ) < h / (2 * e ^ 2) ∧ h / (2 * e ^ 2) < 12907 := by
  unfold e h
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem screening_cloud :
    (2.220e-7 : ℝ) < h * 1.57e6 / (2 * π * kB * 54) ∧ h * 1.57e6 / (2 * π * kB * 54) < 2.221e-7 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hd : (0 : ℝ) < 2 * π * kB * 54 := by unfold kB; positivity
  constructor
  · rw [lt_div_iff₀ hd]; unfold h kB; nlinarith
  · rw [div_lt_iff₀ hd]; unfold h kB; nlinarith

end

end WikiPhysics.KondoEffect
