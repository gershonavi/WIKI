import WikiPhysics.Basic

/-!
# Quantum Schottky effect (אפקט שוטקי הקוונטי)

No experimental axiom. The Coulomb constant `k_e = 8.9875517923 × 10⁹ N m²/C²` is used as an
input number.

Exact checks:
* the image-force barrier `V(x) = −k/(4x) − eFx` (with `k = k_e e²`): at `x_m² = k/(4eF)` the two
  terms are equal, `k/(4x_m) = eF x_m`, so `V(x_m) = −2eF x_m`, and `(2eF x_m)² = k e F`:
  the barrier is lowered by `√(k e F) = √(e³F/(4πε₀))` (Schottky);
* the WKB phase between the surface and the barrier top contains
  `∫₀¹ (1 − u)/√u du`; with `u = s²` it is `∫₀¹ 2(1 − s²) ds = 4/3`;
* lowering for `F = 10⁸ V/m`: `√(k_e e F)` (in volts) is between 0.379 and 0.380;
* scaling: `x_m ∝ F^{-1/2}` and the phase `∝ √F · x_m^{3/2} ∝ F^{-1/4}` — checked as
  `(√F)·(F^{-1/2})^{3/2} = F^{-1/4}` for `F > 0` with real powers.
-/

namespace WikiPhysics.QuantumSchottkyEffect

open WikiPhysics Real

theorem barrier_top (k eF xm : ℝ) (hx : 0 < xm) (heF : 0 < eF) (h : xm ^ 2 = k / (4 * eF)) :
    k / (4 * xm) = eF * xm ∧ (2 * eF * xm) ^ 2 = k * eF := by
  have heF' : eF ≠ 0 := heF.ne'
  have hx' : xm ≠ 0 := hx.ne'
  have hk : k = 4 * eF * xm ^ 2 := by
    rw [h]; field_simp
  constructor
  · rw [hk]; field_simp <;> ring
  · rw [hk]; ring

theorem phase_integral : ∫ s in (0 : ℝ)..1, 2 * (1 - s ^ 2) = 4 / 3 := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const
      ((continuous_pow 2).intervalIntegrable 0 1), integral_pow]
  norm_num

theorem lowering_1e8 :
    0.379 < Real.sqrt (8.9875517923e9 * e * 1e8) ∧ Real.sqrt (8.9875517923e9 * e * 1e8) < 0.380 := by
  unfold e
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem phase_scaling (F : ℝ) (hF : 0 < F) :
    F ^ ((1 : ℝ) / 2) * (F ^ (-(1 : ℝ) / 2)) ^ ((3 : ℝ) / 2) = F ^ (-(1 : ℝ) / 4) := by
  rw [← Real.rpow_mul hF.le, ← Real.rpow_add hF]
  norm_num

end WikiPhysics.QuantumSchottkyEffect
