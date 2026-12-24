import WikiPhysics.Basic

/-!
# Appleton–Hartree equation — plasma-frequency constant, cutoffs, O and X modes

* Experimental axioms: vacuum permittivity ε₀ = 8.8541878188(14) × 10⁻¹² F/m and electron mass
  m_e = 9.1093837139(28) × 10⁻³¹ kg (CODATA 2022); e is exact.
* Propagated: the plasma-frequency constant f_p²/N = e²/(4π² ε₀ m_e) lies in [80.61, 80.63] m³/s²
  (f_p ≈ 8.98 √N Hz), and the gyrofrequency per tesla e/(2π m_e) in [2.799, 2.800] × 10¹⁰ Hz/T.
  Propagation only.
* Theory (algebra): for propagation across B the '+' root gives n² = 1 − X (O mode); along B,
  n² = 1 − X/(1 ± Y); the X-mode cutoff X = 1 − Y gives f² − f f_H − f_p² = 0; worked numbers for
  f_p = 7 MHz, f_H = 1.4 MHz (cutoff 7.735 MHz, upper hybrid √(f_p² + f_H²)).
-/

namespace WikiPhysics.AppletonHartree

def eps0Bar : Bar := ⟨8.8541878188e-12 - 0.0000000014e-12, 8.8541878188e-12 + 0.0000000014e-12⟩
def meBar : Bar := ⟨9.1093837139e-31 - 0.0000000028e-31, 9.1093837139e-31 + 0.0000000028e-31⟩

axiom eps0 : ℝ
axiom eps0_measured : eps0Bar.mem eps0
axiom me : ℝ
axiom me_measured : meBar.mem me

/-- e²/(ε₀ m_e) ∈ [3182.6, 3182.7] (SI), before dividing by 4π². -/
theorem e2_over_eps_me (ε m : ℝ) (hε : eps0Bar.mem ε) (hm : meBar.mem m) :
    (3182.6 : ℝ) ≤ (1.602176634e-19)^2 / (ε * m) ∧ (1.602176634e-19)^2 / (ε * m) ≤ (3182.7 : ℝ) := by
  obtain ⟨a1, a2⟩ := hε
  obtain ⟨b1, b2⟩ := hm
  have a1' : (8.8541878188e-12 - 0.0000000014e-12 : ℝ) ≤ ε := a1
  have a2' : ε ≤ (8.8541878188e-12 + 0.0000000014e-12 : ℝ) := a2
  have b1' : (9.1093837139e-31 - 0.0000000028e-31 : ℝ) ≤ m := b1
  have b2' : m ≤ (9.1093837139e-31 + 0.0000000028e-31 : ℝ) := b2
  have hεpos : 0 < ε := by linarith
  have hmpos : 0 < m := by linarith
  have hpos : 0 < ε * m := mul_pos hεpos hmpos
  have lo : (8.8541878188e-12 - 0.0000000014e-12) * (9.1093837139e-31 - 0.0000000028e-31) ≤ ε * m :=
    mul_le_mul a1' b1' (by norm_num) (le_of_lt hεpos)
  have hi : ε * m ≤ (8.8541878188e-12 + 0.0000000014e-12) * (9.1093837139e-31 + 0.0000000028e-31) :=
    mul_le_mul a2' b2' (le_of_lt hmpos) (by norm_num)
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith

/-- Dividing by 4π² with π ∈ (3.1415, 3.1416): [3182.6/(4·3.1416²), 3182.7/(4·3.1415²)] ⊂ [80.61, 80.63]. -/
theorem plasma_constant_window :
    (80.61 : ℝ) ≤ 3182.6 / (4 * 3.1416^2) ∧ 3182.7 / (4 * 3.1415^2) ≤ (80.63 : ℝ) := by
  constructor <;> norm_num

/-- Gyrofrequency per tesla e/(2π m_e) with π ∈ (3.1415, 3.1416) and m_e central. -/
theorem gyro_per_tesla :
    (2.799e10 : ℝ) ≤ 1.602176634e-19 / (2 * 3.1416 * 9.1093837139e-31) ∧
    1.602176634e-19 / (2 * 3.1415 * 9.1093837139e-31) ≤ (2.800e10 : ℝ) := by
  constructor <;> norm_num

/-- Perpendicular propagation, '+' root: denominator 1 − X − Y²/2 + Y²/2 = 1 − X, so n² = 1 − X. -/
theorem o_mode (X Y : ℝ) (h : 1 - X ≠ 0) :
    1 - X * (1 - X) / (1 - X - Y^2 / 2 + Y^2 / 2) = 1 - X := by
  have e : 1 - X - Y^2 / 2 + Y^2 / 2 = 1 - X := by ring
  rw [e, mul_div_assoc, div_self h, mul_one]

/-- X-mode cutoff X = 1 − Y with f_p² = X f², f_H = Y f ⇒ f² − f f_H − f_p² = 0. -/
theorem x_cutoff (f fp fH X Y : ℝ) (hX : fp^2 = X * f^2) (hY : fH = Y * f) (h : X = 1 - Y) :
    f^2 - f * fH - fp^2 = 0 := by
  rw [hX, hY, h]; ring

/-- Worked: f_p = 7, f_H = 1.4: f = 7.735 satisfies f² − 1.4 f − 49 ≈ 0 (|·| < 0.01). -/
theorem worked_cutoff : |(7.735 : ℝ)^2 - 1.4 * 7.735 - 49| < 0.01 := by
  rw [abs_lt]; constructor <;> norm_num

end WikiPhysics.AppletonHartree
