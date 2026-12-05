import WikiPhysics.Basic

/-!
# Nuclear magnetic resonance spectroscopy (ספקטרוסקופיית תהודה מגנטית גרעינית)

* Larmor frequency ν = (γ/2π)B with γ_p/2π = 42.577478 MHz/T: 21.14 T ↔ 900 MHz, 9.4 T ↔ 400 MHz.
* Population difference at 400 MHz, 298.15 K: (N₊ − N₋)/N ≈ hν/(2k_BT) ≈ 3.2·10⁻⁵ (linear in B).
* 90° pulse of 8 μs: γB₁/2π = 1/(4·8 μs) = 31.25 kHz, B₁ ≈ 0.73 mT.
* Inversion recovery M_z = M₀(1 − 2e^{−τ/T₁}) vanishes at τ = T₁ ln 2.
* AB system: intensities (1 ∓ sin 2θ) sum to 4; inner lines are D − J apart (D = √(Δν² + J²)).
* NOE ∝ r⁻⁶: doubling the distance divides it by 64. Magic angle: cos²θ = 1/3 ⇒ 3cos²θ − 1 = 0.
* Shielding: free proton γ_p/2π ∈ [42.5774784, 42.5774786] MHz/T (CODATA), proton in water (sphere,
  25 °C) γ′_p/2π = 42.57638474(46) MHz/T. σ = 1 − γ′/γ ≈ 25.7 ppm > 0: shielding LOWERS the resonance
  frequency (and ΔE); "shielded nuclei have higher ΔE" is excluded.
-/

namespace WikiPhysics.NMRSpectroscopy

open Real

theorem larmor_900 : 900.0 < (42.577478 : ℝ) * 21.14 ∧ (42.577478 : ℝ) * 21.14 < 900.2 := by
  constructor <;> norm_num

theorem larmor_400 : 400.0 < (42.577478 : ℝ) * 9.4 ∧ (42.577478 : ℝ) * 9.4 < 400.3 := by
  constructor <;> norm_num

theorem population_difference :
    3.2e-5 < h * 400e6 / (2 * kB * 298.15) ∧ h * 400e6 / (2 * kB * 298.15) < 3.3e-5 := by
  unfold h kB; constructor <;> norm_num

theorem pulse_field : 7.3e-4 < (1 / (4 * 8e-6)) / (42.577478e6 : ℝ) ∧ (1 / (4 * 8e-6)) / (42.577478e6 : ℝ) < 7.4e-4 := by
  constructor <;> norm_num

theorem inversion_null (T1 : ℝ) (hT : T1 ≠ 0) : 1 - 2 * Real.exp (-(T1 * Real.log 2 / T1)) = 0 := by
  rw [mul_div_cancel_left₀ _ hT, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

theorem ab_intensities (s : ℝ) : (1 - s) + (1 + s) + (1 + s) + (1 - s) = 4 := by ring

theorem ab_inner_separation (D J : ℝ) : (D / 2 - J / 2) - (-D / 2 + J / 2) = D - J := by ring

theorem noe_distance (r : ℝ) : 1 / (2 * r) ^ 6 = 1 / r ^ 6 / 64 := by ring

theorem magic_angle (c : ℝ) (hc : c ^ 2 = 1 / 3) : 3 * c ^ 2 - 1 = 0 := by rw [hc]; norm_num

/-! ## Shielding lowers the frequency -/

axiom gamma_free : ℝ
axiom gamma_free_bar : (Bar.mk 42.5774784 42.5774786).mem gamma_free
axiom gamma_water : ℝ
axiom gamma_water_bar : (pm 42.57638474 0.00000046).mem gamma_water

theorem shielding_within_error_bar (g g' : ℝ) (hg : (Bar.mk 42.5774784 42.5774786).mem g)
    (hg' : (pm 42.57638474 0.00000046).mem g') : 25.6e-6 < 1 - g' / g ∧ 1 - g' / g < 25.8e-6 := by
  obtain ⟨a1, a2⟩ := hg
  obtain ⟨b1, b2⟩ := hg'
  norm_num at a1 a2 b1 b2
  have hpos : 0 < g := by linarith
  constructor
  · rw [show 1 - g' / g = (g - g') / g by rw [sub_div, div_self hpos.ne'], lt_div_iff₀ hpos]; nlinarith
  · rw [show 1 - g' / g = (g - g') / g by rw [sub_div, div_self hpos.ne'], div_lt_iff₀ hpos]; nlinarith

theorem deshielding_claim_excluded (g g' : ℝ) (hg : (Bar.mk 42.5774784 42.5774786).mem g)
    (hg' : (pm 42.57638474 0.00000046).mem g') : ¬ (g ≤ g') := by
  obtain ⟨a1, _⟩ := hg
  obtain ⟨_, b2⟩ := hg'
  norm_num at a1 b2; intro h; linarith

end WikiPhysics.NMRSpectroscopy
