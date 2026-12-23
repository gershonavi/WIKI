import WikiPhysics.Basic

/-!
# Acoustic wave equation — characteristic speeds, wavenumbers and spreading laws

* Experimental axiom: speed of sound in pure water at 20 °C, c = 1482.36 ± 0.015 m/s
  (Del Grosso & Mader 1972).
* Within: the number of wavelengths per metre at 1 kHz, f/c = k/2π, lies in
  [0.674593, 0.674607] m⁻¹ for every c in the bar (propagation of the bar).
* Excluded: the round oceanographic value 1500 m/s, which would give f/c = 0.6667 m⁻¹.
* Calculations: the first-order system q_t + A q_x = 0 with A = [[u₀, K₀],[1/ρ₀, u₀]] has
  characteristic speeds λ = u₀ ± c with c² = K₀/ρ₀ (checked: det(A − λI) = 0); spherical waves
  lose 20·log₁₀2 ≈ 6.02 dB and cylindrical waves 10·log₁₀2 ≈ 3.01 dB per doubling of distance
  (log₁₀2 as a hypothesis).
-/

namespace WikiPhysics.AcousticWaveEquation

axiom cWater : ℝ
axiom delGrossoMader : (pm 1482.36 0.015).mem cWater

theorem cycles_per_metre_within_error_bar (c : ℝ) (hc : (pm 1482.36 0.015).mem c) :
    0.674593 ≤ 1000 / c ∧ 1000 / c ≤ 0.674607 := by
  unfold pm Bar.mem at hc; obtain ⟨h1, h2⟩ := hc
  have hpos : 0 < c := by linarith
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith

theorem oceanographic_excluded : ¬ (0.674593 ≤ (1000 : ℝ) / 1500) := by norm_num

/-- det(A − λI) = (u₀ − λ)² − K₀/ρ₀ vanishes at λ = u₀ ± c when c² = K₀/ρ₀. -/
theorem characteristic_speeds (u0 c K ρ : ℝ) (hρ : ρ ≠ 0) (hc : c ^ 2 = K / ρ) :
    (u0 - (u0 + c)) * (u0 - (u0 + c)) - K * (1 / ρ) = 0 ∧
      (u0 - (u0 - c)) * (u0 - (u0 - c)) - K * (1 / ρ) = 0 := by
  constructor
  · have : (u0 - (u0 + c)) * (u0 - (u0 + c)) = c ^ 2 := by ring
    rw [this, hc]; ring
  · have : (u0 - (u0 - c)) * (u0 - (u0 - c)) = c ^ 2 := by ring
    rw [this, hc]; ring

theorem spherical_doubling (L : ℝ) (hL : 0.30102 < L ∧ L < 0.30103) :
    6.0204 < 20 * L ∧ 20 * L < 6.0206 := by
  obtain ⟨h1, h2⟩ := hL; constructor <;> linarith

theorem cylindrical_doubling (L : ℝ) (hL : 0.30102 < L ∧ L < 0.30103) :
    3.0102 < 10 * L ∧ 10 * L < 3.0103 := by
  obtain ⟨h1, h2⟩ := hL; constructor <;> linarith

end WikiPhysics.AcousticWaveEquation
