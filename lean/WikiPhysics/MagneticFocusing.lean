import WikiPhysics.Basic

/-!
# Magnetic focusing in solids (מיקוד מגנטי)

No experimental axiom. The Fermi wave numbers (copper 1.36 × 10¹⁰ m⁻¹, GaAs two-dimensional
electron gas 1.3729 × 10⁸ m⁻¹) and contact separations are input numbers.

Exact checks:
* an electron leaving the emitter at angle `t₀` returns to the surface at `x = 2R_c sin t₀`
  (here: `R_c (sin t₀ − sin(t₀ − 2t₀)) = 2R_c sin t₀`), and `2R_c sin t₀ ≤ 2R_c`, with equality
  at `t₀ = π/2`: the landing points pile up at `L = 2R_c` (a caustic);
* the focusing fields: `2R_c = L/n` with `R_c = ħk_F/(eB)` gives `B_n = n·2ħk_F/(eL)`;
* copper, L = 100 µm: `B₁` between 0.179 and 0.180 T; 2DEG, L = 3 µm: between 0.0602 and 0.0603 T;
* longitudinal (Sharvin) focusing: `B = 2πħk_F/(eL)` is π times the transverse `B₁`.
-/

namespace WikiPhysics.MagneticFocusing

open WikiPhysics Real

def hbar : ℝ := 1.054571817e-34

theorem landing_point (Rc t0 : ℝ) :
    Rc * (Real.sin t0 - Real.sin (t0 - 2 * t0)) = 2 * Rc * Real.sin t0 := by
  rw [show t0 - 2 * t0 = -t0 by ring, Real.sin_neg]; ring

theorem caustic (Rc t0 : ℝ) (hR : 0 ≤ Rc) : 2 * Rc * Real.sin t0 ≤ 2 * Rc := by
  have := Real.sin_le_one t0
  nlinarith

theorem caustic_max (Rc : ℝ) : 2 * Rc * Real.sin (π / 2) = 2 * Rc := by
  rw [Real.sin_pi_div_two]; ring

theorem focusing_field (n k e' L B : ℝ) (hB : B ≠ 0) (hL : L ≠ 0) (hn : n ≠ 0) (he : e' ≠ 0)
    (h : 2 * (hbar * k / (e' * B)) = L / n) : B = n * (2 * hbar * k / (e' * L)) := by
  rw [mul_div_assoc', div_eq_div_iff (mul_ne_zero he hB) hn] at h
  rw [mul_div_assoc', eq_div_iff (mul_ne_zero he hL)]
  linear_combination -h

theorem copper_B1 :
    0.179 < 2 * hbar * 1.36e10 / (e * 1e-4) ∧ 2 * hbar * 1.36e10 / (e * 1e-4) < 0.180 := by
  unfold hbar e
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem twodeg_B1 :
    0.0602 < 2 * hbar * 1.3729e8 / (e * 3e-6) ∧ 2 * hbar * 1.3729e8 / (e * 3e-6) < 0.0603 := by
  unfold hbar e
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem longitudinal_ratio (x : ℝ) : 2 * π * x / 2 = π * x := by ring

end WikiPhysics.MagneticFocusing
