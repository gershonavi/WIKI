import Mathlib

/-!
# Acoustic metamaterial (מטא-חומר אקוסטי)

What is checked:
* `inner_mass`: from `−m₂ω²u₂ = −k(u₂ − u₁)` with `k = m₂ω₀²`, `u₂ = ω₀²/(ω₀² − ω²)·u₁`.
* `spring_force`: then `k(u₁ − u₂) = m₂·ω₀²/(ω₀² − ω²)·(−ω²u₁)`, so
  `m_eff = m₁ + m₂ω₀²/(ω₀² − ω²)`.
* `upper_edge`: `m_eff = 0` at `ω² = ω₀²(1 + m₂/m₁)`.
* `meff_examples`: for `m₁ = m₂ = 1`, `f₀ = 500 Hz`: `m_eff(550) ∈ (−3.77, −3.76)`,
  `m_eff(300) = 2.5625`, `m_eff(750) = 0.2`.
* `helmholtz_sq`: `(ρc²A²/V)/(ρAL) = c²·A/(VL)` (the density cancels).
* `neck_root`: `√(π·1e-4/(1e-3·0.067))` lies between 2.165 and 2.166.
* `helmholtz_within_error_bar`: with the axiom on the speed of sound, the bottle's resonance
  `c/(2π)·√(A/(VL'))` lies between 118.1 and 118.5 Hz.
* `bragg_within_error_bar`: `c/(2a)` for `a = 0.1 m` lies between 1715 and 1717.5 Hz.
* `modulus_edge`, `modulus_band`: `K₀/K_eff = 0` at `ω² = ω₀²(1+F)`, and
  `118·√1.3` lies between 134.5 and 134.6 Hz.

**Experimental axiom (our bar).** `sound_speed_air`: the speed of sound in dry air at 20 °C
lies between 343.0 and 343.5 m/s (the usual value is about 343.2 m/s); the bar is ours.
Masses, resonance frequencies, bottle dimensions, the end correction `1.7 r`, `F = 0.3` and the
cylinder spacing are illustrative inputs.

Not checked: the transfer-matrix transmission curve in the figure, negative refraction,
transformation acoustics, and the experimental systems described in the history.
-/

namespace WikiPhysics.AcousticMetamaterial

noncomputable section

theorem inner_mass (m2 w0 w u1 u2 : ℝ) (hd : w0 ^ 2 - w ^ 2 ≠ 0)
    (h : -m2 * w ^ 2 * u2 = -(m2 * w0 ^ 2) * (u2 - u1)) (hm : m2 ≠ 0) :
    u2 = w0 ^ 2 / (w0 ^ 2 - w ^ 2) * u1 := by
  have h2 : u2 * (w0 ^ 2 - w ^ 2) = w0 ^ 2 * u1 := by
    have := h
    have h3 : m2 * (u2 * (w0 ^ 2 - w ^ 2) - w0 ^ 2 * u1) = 0 := by linear_combination this
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact absurd h4 hm
    · linarith
  rw [div_mul_eq_mul_div, eq_div_iff hd]
  exact h2

theorem spring_force (m2 w0 w u1 : ℝ) (hd : w0 ^ 2 - w ^ 2 ≠ 0) :
    m2 * w0 ^ 2 * (u1 - w0 ^ 2 / (w0 ^ 2 - w ^ 2) * u1)
      = m2 * (w0 ^ 2 / (w0 ^ 2 - w ^ 2)) * (-(w ^ 2) * u1) := by
  first | (field_simp; ring) | field_simp

theorem upper_edge (m1 m2 w0 : ℝ) (h1 : m1 ≠ 0) (h2 : m2 ≠ 0) (hw : w0 ≠ 0) :
    m1 + m2 * (w0 ^ 2 / (w0 ^ 2 - w0 ^ 2 * (1 + m2 / m1))) = 0 := by
  have e : w0 ^ 2 - w0 ^ 2 * (1 + m2 / m1) = -(w0 ^ 2 * m2 / m1) := by ring
  rw [e]
  have : w0 ^ 2 * m2 / m1 ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero 2 hw) h2) h1
  first | (field_simp; ring) | field_simp

theorem meff_examples :
    (-3.77 : ℝ) < 1 + 500 ^ 2 / (500 ^ 2 - 550 ^ 2) ∧ 1 + (500 : ℝ) ^ 2 / (500 ^ 2 - 550 ^ 2) < -3.76 ∧
      1 + (500 : ℝ) ^ 2 / (500 ^ 2 - 300 ^ 2) = 2.5625 ∧
      1 + (500 : ℝ) ^ 2 / (500 ^ 2 - 750 ^ 2) = 0.2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem helmholtz_sq (ρ c A V L : ℝ) (hρ : ρ ≠ 0) (hA : A ≠ 0) (hV : V ≠ 0) (hL : L ≠ 0) :
    (ρ * c ^ 2 * A ^ 2 / V) / (ρ * A * L) = c ^ 2 * (A / (V * L)) := by
  first | (field_simp; ring) | field_simp

theorem neck_root :
    (2.165 : ℝ) < Real.sqrt (Real.pi * 1e-4 / (1e-3 * 0.067)) ∧
      Real.sqrt (Real.pi * 1e-4 / (1e-3 * 0.067)) < (2.166 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor
  · rw [show (2.165 : ℝ) = Real.sqrt (2.165 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    apply Real.sqrt_lt_sqrt (by norm_num)
    rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [show (2.166 : ℝ) = Real.sqrt (2.166 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    apply Real.sqrt_lt_sqrt (by positivity)
    rw [div_lt_iff₀ (by norm_num)]; nlinarith

/-- Speed of sound in dry air at 20 °C (m/s); our bar. -/
axiom cAir : ℝ
axiom sound_speed_air : (343.0 : ℝ) < cAir ∧ cAir < (343.5 : ℝ)

theorem helmholtz_within_error_bar :
    (118.1 : ℝ) < cAir / (2 * Real.pi) * Real.sqrt (Real.pi * 1e-4 / (1e-3 * 0.067)) ∧
      cAir / (2 * Real.pi) * Real.sqrt (Real.pi * 1e-4 / (1e-3 * 0.067)) < (118.5 : ℝ) := by
  obtain ⟨c1, c2⟩ := sound_speed_air
  obtain ⟨s1, s2⟩ := neck_root
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : 0 < 2 * Real.pi := by positivity
  generalize Real.sqrt (Real.pi * 1e-4 / (1e-3 * 0.067)) = s at s1 s2 ⊢
  have e : cAir / (2 * Real.pi) * s = (cAir * s) / (2 * Real.pi) := by ring
  rw [e]
  have hs : 0 < s := by linarith
  have hc : 0 < cAir := by linarith
  constructor
  · rw [lt_div_iff₀ hp]
    nlinarith [mul_pos (sub_pos.mpr c1) (sub_pos.mpr s1), mul_pos hc hs]
  · rw [div_lt_iff₀ hp]
    nlinarith [mul_pos (sub_pos.mpr c2) hs, mul_pos hc (sub_pos.mpr s2)]

theorem bragg_within_error_bar : (1715 : ℝ) < cAir / (2 * 0.1) ∧ cAir / (2 * 0.1) < (1717.5 : ℝ) := by
  obtain ⟨c1, c2⟩ := sound_speed_air
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

theorem modulus_edge (F w0 : ℝ) (hF : F ≠ 0) (hw : w0 ≠ 0) :
    1 - F * w0 ^ 2 / (w0 ^ 2 * (1 + F) - w0 ^ 2) = 0 := by
  have e : w0 ^ 2 * (1 + F) - w0 ^ 2 = F * w0 ^ 2 := by ring
  rw [e]
  have : F * w0 ^ 2 ≠ 0 := mul_ne_zero hF (pow_ne_zero 2 hw)
  rw [div_self this]; ring

theorem modulus_band : (134.5 : ℝ) < 118 * Real.sqrt 1.3 ∧ 118 * Real.sqrt 1.3 < (134.6 : ℝ) := by
  have h1 : (1.1401 : ℝ) < Real.sqrt 1.3 := by
    rw [show (1.1401 : ℝ) = Real.sqrt (1.1401 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : Real.sqrt 1.3 < (1.1402 : ℝ) := by
    rw [show (1.1402 : ℝ) = Real.sqrt (1.1402 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor <;> linarith

end

end WikiPhysics.AcousticMetamaterial
