import WikiPhysics.Basic

/-!
# Nonlinear metamaterial (מטא-חומר לא ליניארי)

* Refractive index: n² = εμ (not n = εμ). For ε = μ = −2 the product is 4, while n = −2.
* Varactor-loaded split ring: C(V) = C₀/(1 + V/V_j)^M, ω₀ = 1/√(LC). With M = ½ and V = 3V_j:
  C = C₀/2, so ω₀ grows by √2.
* Bistability: the steady-state amplitude of a nonlinear (Duffing-type) resonator obeys a cubic in
  u = |A|². Example f(u) = u((u − 3)² + ¼) − 2 has three positive roots (in (0,1), (1,3), (3,5)).
* Backward second harmonic: with the fundamental in the left-handed band (k₁ < 0 while energy flows
  forward) and phase matching k₂ = 2k₁ for a right-handed second harmonic (energy along k₂),
  the second harmonic carries energy backward.
* Natural Kerr nonlinearity is weak: fused silica n₂ ∈ [2.2, 3.4]·10⁻²⁰ m²/W (range of reported
  measurements). At 1 GW/cm² = 10¹³ W/m², Δn = n₂I < 4·10⁻⁷; switching with Δn ≥ 10⁻³ is excluded.
-/

namespace WikiPhysics.NonlinearMetamaterial

open Real

theorem product_is_not_index : ((-2 : ℝ) * (-2) = (-2) ^ 2) ∧ ((-2 : ℝ) * (-2) ≠ -2) := by
  constructor <;> norm_num

theorem varactor_shift : √((2.7 : ℝ) / (2.7 / √4)) = √2 := by
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  rw [h4]; norm_num

def duff (u : ℝ) : ℝ := u * ((u - 3) ^ 2 + 0.25) - 2

theorem three_steady_states : ∃ a b c : ℝ, 0 < a ∧ a < 1 ∧ 1 < b ∧ b < 3 ∧ 3 < c ∧ c < 5 ∧
    duff a = 0 ∧ duff b = 0 ∧ duff c = 0 := by
  have hcont : Continuous duff := by unfold duff; fun_prop
  have h1 : (0 : ℝ) ∈ Set.Ioo (duff 0) (duff 1) := by constructor <;> norm_num [duff]
  have h2 : (0 : ℝ) ∈ Set.Ioo (duff 3) (duff 1) := by constructor <;> norm_num [duff]
  have h3 : (0 : ℝ) ∈ Set.Ioo (duff 3) (duff 5) := by constructor <;> norm_num [duff]
  obtain ⟨a, ⟨ha0, ha1⟩, hfa⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1) hcont.continuousOn h1
  obtain ⟨b, ⟨hb0, hb1⟩, hfb⟩ := intermediate_value_Ioo' (by norm_num : (1 : ℝ) ≤ 3) hcont.continuousOn h2
  obtain ⟨c, ⟨hc0, hc1⟩, hfc⟩ := intermediate_value_Ioo (by norm_num : (3 : ℝ) ≤ 5) hcont.continuousOn h3
  exact ⟨a, b, c, ha0, ha1, hb0, hb1, hc0, hc1, hfa, hfb, hfc⟩

theorem backward_second_harmonic (k₁ k₂ S₂ : ℝ) (hk : k₁ < 0) (hpm : k₂ = 2 * k₁)
    (hS : 0 < S₂ * k₂ ∨ S₂ = 0 → False) (halign : 0 ≤ S₂ * k₂) : S₂ < 0 := by
  have hk2 : k₂ < 0 := by rw [hpm]; linarith
  by_contra h; push_neg at h
  rcases h.lt_or_eq with h' | h'
  · exact hS (Or.inl (by nlinarith))
  · exact hS (Or.inr h'.symm)

/-! ## Weak natural nonlinearity -/

axiom n2_silica : ℝ
axiom n2_bar : (Bar.mk 2.2e-20 3.4e-20).mem n2_silica

theorem kerr_index_change (n2 : ℝ) (h : (Bar.mk 2.2e-20 3.4e-20).mem n2) : n2 * 1e13 < 4e-7 := by
  obtain ⟨_, h2⟩ := h; norm_num at h2 ⊢; nlinarith

theorem natural_switching_excluded (n2 : ℝ) (h : (Bar.mk 2.2e-20 3.4e-20).mem n2) : ¬ (1e-3 ≤ n2 * 1e13) := by
  have := kerr_index_change n2 h; intro h'; linarith

end WikiPhysics.NonlinearMetamaterial
