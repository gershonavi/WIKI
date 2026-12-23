import WikiPhysics.Basic

/-!
# Acousto-optics — a Debye–Sears cell in water

* Experimental axiom: speed of sound in pure water at 20 °C, c = 1482.36 ± 0.015 m/s
  (Del Grosso & Mader 1972). Debye and Sears (1932) used exactly such a liquid cell.
* Within: for a 5 MHz ultrasonic grating (Λ = c/f) and a He–Ne laser (λ = 632.8 nm) the
  first-order diffraction angle has sin θ₁ = λf/c in [2.13441e-3, 2.13446e-3]; the Klein–Cook
  parameter Q = 2πλℓf²/(nc²) with ℓ = 1 cm and n = 1.333 lies in [0.3393, 0.3394]. Both
  propagate the bar (λ, ℓ, n, f taken as given). Q < 1: the cell works in the Raman–Nath regime.
* Excluded: the Bragg regime (Q ≥ 1) for these parameters.
* Calculations: the Klein–Cook numerator 2π·632.8·10⁻⁹·0.01·(5·10⁶)²/1.333 (π as a hypothesis)
  lies in [745686, 745687] m²/s².
-/

namespace WikiPhysics.AcoustoOptics

axiom cWater : ℝ
axiom delGrossoMader : (pm 1482.36 0.015).mem cWater

theorem first_order_within_error_bar (c : ℝ) (hc : (pm 1482.36 0.015).mem c) :
    2.13441e-3 ≤ 632.8e-9 * 5e6 / c ∧ 632.8e-9 * 5e6 / c ≤ 2.13446e-3 := by
  unfold pm Bar.mem at hc; obtain ⟨h1, h2⟩ := hc
  have hpos : 0 < c := by linarith
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith

theorem klein_cook_numerator (p : ℝ) (hp : 3.14159265 < p ∧ p < 3.14159266) :
    745686 ≤ 2 * p * 632.8e-9 * 0.01 * (5e6) ^ 2 / 1.333 ∧
      2 * p * 632.8e-9 * 0.01 * (5e6) ^ 2 / 1.333 ≤ 745687 := by
  obtain ⟨h1, h2⟩ := hp
  constructor
  · rw [le_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_le_iff₀ (by norm_num)]; nlinarith

theorem klein_cook_within_error_bar (N c : ℝ) (hN : 745686 ≤ N ∧ N ≤ 745687)
    (hc : (pm 1482.36 0.015).mem c) : 0.3393 ≤ N / c ^ 2 ∧ N / c ^ 2 ≤ 0.3394 := by
  unfold pm Bar.mem at hc; obtain ⟨h1, h2⟩ := hc; obtain ⟨n1, n2⟩ := hN
  have hpos : 0 < c ^ 2 := pow_pos (by linarith) 2
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith

theorem bragg_excluded (N c : ℝ) (hN : 745686 ≤ N ∧ N ≤ 745687)
    (hc : (pm 1482.36 0.015).mem c) : ¬ (1 ≤ N / c ^ 2) := by
  have := (klein_cook_within_error_bar N c hN hc).2; intro h; linarith

end WikiPhysics.AcoustoOptics
