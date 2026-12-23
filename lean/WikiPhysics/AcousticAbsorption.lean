import WikiPhysics.Basic

/-!
# Absorption (acoustics) — impedance mismatch, Sabine's formula, a classroom

* Experimental axiom: speed of sound in pure water at 20 °C, c = 1482.36 ± 0.015 m/s
  (Del Grosso & Mader 1972; the same axiom as in AcousticDopplerVelocimetry).
* Within: with ρ_water = 998.207 kg/m³ the characteristic impedance Z₂ = ρc lies in
  [1.47968, 1.47972]·10⁶ Pa·s/m; with Z₁ = 413.26 Pa·s/m for air at 20 °C, the energy fraction
  transmitted at normal incidence, 4Z₁Z₂/(Z₁+Z₂)², is decreasing in Z₂ (proved for Z₂ > Z₁) and
  lies in [0.0011164, 0.0011166] at both ends of the impedance range. This propagates the bar
  through the formula; the fraction itself was not measured here.
* Excluded: "half the sound enters the water" (0.5) and 1 %.
* Calculations: Sabine's constant 24·ln 10/c for c = 343.2 m/s (ln 10 as a hypothesis) is 0.1610;
  a porous layer with impedance 2ρc absorbs 8/9 at normal incidence; the worked classroom
  (V = 240 m³, A = 88.64 m² sabins) has T₆₀ ≈ 0.436 s.
-/

namespace WikiPhysics.AcousticAbsorption

axiom cWater : ℝ
axiom delGrossoMader : (pm 1482.36 0.015).mem cWater

theorem impedance_within_error_bar (c : ℝ) (hc : (pm 1482.36 0.015).mem c) :
    1.47968e6 ≤ 998.207 * c ∧ 998.207 * c ≤ 1.47972e6 := by
  unfold pm Bar.mem at hc; obtain ⟨h1, h2⟩ := hc; constructor <;> nlinarith

/-- Energy transmission coefficient at normal incidence. -/
noncomputable def trans (z1 z2 : ℝ) : ℝ := 4 * z1 * z2 / (z1 + z2) ^ 2

/-- For 0 < Z₁ < a ≤ b the transmission decreases: T(b) ≤ T(a). -/
theorem trans_decreasing (z1 a b : ℝ) (h0 : 0 < z1) (ha : z1 < a) (hab : a ≤ b) :
    trans z1 b ≤ trans z1 a := by
  unfold trans
  have hA : 0 < (z1 + a) ^ 2 := pow_pos (by linarith) 2
  have hB : 0 < (z1 + b) ^ 2 := pow_pos (by linarith) 2
  rw [div_le_div_iff₀ hB hA]
  have key : 0 ≤ (b - a) * (a * b - z1 ^ 2) := by
    apply mul_nonneg <;> nlinarith
  nlinarith [mul_nonneg h0.le key]

theorem trans_low_end : 0.0011164 ≤ trans 413.26 1.47972e6 := by
  unfold trans; rw [le_div_iff₀ (by norm_num)]; norm_num

theorem trans_high_end : trans 413.26 1.47968e6 ≤ 0.0011166 := by
  unfold trans; rw [div_le_iff₀ (by norm_num)]; norm_num

theorem half_excluded : ¬ (0.5 ≤ trans 413.26 1.47968e6) := by
  intro h; have := trans_high_end; linarith

theorem one_percent_excluded : ¬ (0.01 ≤ trans 413.26 1.47968e6) := by
  intro h; have := trans_high_end; linarith

/-- Sabine's constant 24 ln 10 / c with c = 343.2 m/s. -/
theorem sabine_constant (L : ℝ) (hL : 2.302585 < L ∧ L < 2.302586) :
    0.1610 ≤ 24 * L / 343.2 ∧ 24 * L / 343.2 ≤ 0.1611 := by
  obtain ⟨h1, h2⟩ := hL
  constructor
  · rw [le_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_le_iff₀ (by norm_num)]; nlinarith

/-- Porous layer with Z = 2ρc: R = 1/3, α = 1 − R² = 8/9. -/
theorem porous_alpha : (1 : ℝ) - ((2 - 1) / (2 + 1)) ^ 2 = 8 / 9 := by norm_num

/-- Classroom: A = 80·0.10 + 80·0.90 + 108·0.08 = 88.64 and T₆₀ = 0.161·240/88.64. -/
theorem classroom_area : (80 : ℝ) * 0.10 + 80 * 0.90 + 108 * 0.08 = 88.64 := by norm_num

theorem classroom_T60 : 0.435 ≤ (0.161 : ℝ) * 240 / 88.64 ∧ (0.161 : ℝ) * 240 / 88.64 ≤ 0.437 := by
  constructor <;> norm_num

end WikiPhysics.AcousticAbsorption
