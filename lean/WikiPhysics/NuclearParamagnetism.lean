import WikiPhysics.Basic

/-!
# Nuclear paramagnetism (פאראמגנטיות גרעינית)

* **Experimental axiom.** The proton gyromagnetic ratio, CODATA 2022:
  γ_p = 2.6752218708(11) × 10⁸ s⁻¹ T⁻¹.
* **Propagation only.** With μ₀ ≈ 4π × 10⁻⁷, ħ = h/(2π) and the proton density of water
  N = 6.6656 × 10²⁸ m⁻³, the Curie susceptibility χ = μ₀ N γ² ħ²/(4 k_B T) at 300 K is
  `10⁻⁷ N γ² h²/(4π k_B T)`, and `chi_water_bounds` proves it lies between 4.0 × 10⁻⁹
  and 4.05 × 10⁻⁹ for every γ in the bar. The polarisation parameter x = γħB/(2k_BT) at
  1 T and 300 K lies between 3.40 × 10⁻⁶ and 3.42 × 10⁻⁶. There is no independent
  measurement of the static nuclear susceptibility of water to compare with.
* **Algebra.** The high-temperature Curie constant of spin 1/2, I(I+1)/3 = 1/4; the
  demagnetisation estimate T_f = T_i B_f/B_i = 12.5 μK.
-/

namespace WikiPhysics.NuclearParamagnetism

axiom gamma_p : ℝ
axiom gamma_p_bar : (pm 2.6752218708e8 0.0000000011e8).mem gamma_p

noncomputable def chi_water : ℝ := 1e-7 * 6.6656e28 * gamma_p ^ 2 * h ^ 2 / (4 * Real.pi * kB * 300)

theorem chi_water_bounds : 4.0e-9 < chi_water ∧ chi_water < 4.05e-9 := by
  obtain ⟨g1, g2⟩ := gamma_p_bar
  simp only [pm] at g1 g2
  have hg0 : 0 < gamma_p := by linarith
  have hlo : (2.6752218697e8:ℝ) ^ 2 ≤ gamma_p ^ 2 := by nlinarith
  have hhi : gamma_p ^ 2 ≤ (2.6752218719e8:ℝ) ^ 2 := by nlinarith
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hpos : 0 < 4 * Real.pi * kB * 300 := by unfold kB; positivity
  unfold chi_water
  constructor
  · rw [lt_div_iff₀ hpos]; unfold h kB at *; nlinarith
  · rw [div_lt_iff₀ hpos]; unfold h kB at *; nlinarith

noncomputable def x_water : ℝ := gamma_p * h * 1 / (4 * Real.pi * kB * 300)

theorem x_water_bounds : 3.40e-6 < x_water ∧ x_water < 3.42e-6 := by
  obtain ⟨g1, g2⟩ := gamma_p_bar
  simp only [pm] at g1 g2
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hpos : 0 < 4 * Real.pi * kB * 300 := by unfold kB; positivity
  unfold x_water
  constructor
  · rw [lt_div_iff₀ hpos]; unfold h kB at *; nlinarith
  · rw [div_lt_iff₀ hpos]; unfold h kB at *; nlinarith

theorem curie_spin_half : ((1:ℝ) / 2) * (1 / 2 + 1) / 3 = 1 / 4 := by norm_num

theorem demag_estimate : (10e-3:ℝ) * 0.01 / 8 = 12.5e-6 := by norm_num

end WikiPhysics.NuclearParamagnetism
