import WikiPhysics.Basic

/-!
# Atomic force microscope — מיקרוסקופ כוח אטומי

* `optical_lever`: 2 · (3δ/2L) · D = (3D/L) δ, and the factor 1200; `stiff_lever`: k = E w t³/(4L³) ≈ 41.5 N/m.
* `derjaguin_force`: 2πR · (−A/(12πz²)) = −AR/(6z²); `force_gradient`: its derivative is AR/(3z³); `force_example`.
* `snap_in`: z³ = AR/(3k) is where the gradient equals k; numbers for k = 0.2 N/m.
* `frequency_bound`: √(1 + x) lies between 1 + x/2 − x²/2 and 1 + x/2 for |x| ≤ 1/2, the linearisation behind Δf = f₀k′/(2k).
* `tip_convolution`: (R + r)² − (R − r)² = (2√(Rr))², DNA example; `thermal_noise`: k_B T/k at 295 K.

No experimental axiom: lever sizes, Hamaker constant and tip radius are typical design values.
**Not checked:** the beam formulas, Derjaguin's approximation and Hertz's contact formula, which are quoted.
-/

namespace WikiPhysics.AtomicForceMicroscope

noncomputable section

theorem optical_lever (d L D : ℝ) : 2 * (3 * d / (2 * L)) * D = 3 * D / L * d ∧ (3 * 0.05 / 125e-6 : ℝ) = 1200 := by
  constructor
  · by_cases h : L = 0
    · subst h; simp
    · first | (field_simp; done) | (field_simp; ring)
  · norm_num

theorem stiff_lever : |169e9 * 30e-6 * (4e-6) ^ 3 / (4 * (125e-6) ^ 3) - (41.5 : ℝ)| < 0.1 := by
  rw [abs_lt]; constructor <;> norm_num

theorem derjaguin_force (A R z : ℝ) (hz : z ≠ 0) :
    2 * Real.pi * R * (-(A / (12 * Real.pi * z ^ 2))) = -(A * R / (6 * z ^ 2)) := by
  have hp := Real.pi_ne_zero
  first | (field_simp; done) | (field_simp; ring)

theorem force_gradient (A R z : ℝ) (hz : z ≠ 0) :
    HasDerivAt (fun s : ℝ => -(A * R / 6) / s ^ 2) (A * R / (3 * z ^ 3)) z := by
  have h := (hasDerivAt_const z (-(A * R / 6))).div (hasDerivAt_pow 2 z) (pow_ne_zero 2 hz)
  convert h using 1
  push_cast
  first | (field_simp; done) | (field_simp; ring)

theorem force_example : |1e-19 * 1e-8 / (6 * (0.5e-9) ^ 2) * 1e9 - (0.667 : ℝ)| < 0.001 := by
  rw [abs_lt]; constructor <;> norm_num

theorem snap_in : (1.18 : ℝ) ^ 3 < 1 / (3 * 0.2) ∧ 1 / (3 * 0.2) < (1.19 : ℝ) ^ 3 := by constructor <;> norm_num

theorem frequency_bound (x : ℝ) (h1 : -(1 / 2) ≤ x) (h2 : x ≤ 1 / 2) :
    1 + x / 2 - x ^ 2 / 2 ≤ Real.sqrt (1 + x) ∧ Real.sqrt (1 + x) ≤ 1 + x / 2 := by
  constructor
  · apply Real.le_sqrt_of_sq_le
    have e : 1 + x - (1 + x / 2 - x ^ 2 / 2) ^ 2 = x ^ 2 * (3 / 4 + x / 2 - x ^ 2 / 4) := by ring
    have p : 0 ≤ 3 / 4 + x / 2 - x ^ 2 / 4 := by nlinarith
    have q : 0 ≤ x ^ 2 * (3 / 4 + x / 2 - x ^ 2 / 4) := mul_nonneg (sq_nonneg x) p
    linarith
  · rw [Real.sqrt_le_left (by linarith)]
    nlinarith [sq_nonneg x]

theorem frequency_shift : |352000 * (1 / 3) / (2 * 41.5) - (1413.7 : ℝ)| < 0.1 := by
  rw [abs_lt]; constructor <;> norm_num

theorem tip_convolution (R r : ℝ) (h : 0 ≤ R * r) : (R + r) ^ 2 - (R - r) ^ 2 = (2 * Real.sqrt (R * r)) ^ 2 := by
  rw [mul_pow, Real.sq_sqrt h]; ring

theorem dna_width : 12.6 < 4 * Real.sqrt 10 ∧ 4 * Real.sqrt 10 < 12.7 := by
  have a : (3.16 : ℝ) < Real.sqrt 10 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have b : Real.sqrt 10 < 3.17 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

/-- mean square deflection in nm² for k = 0.2 N/m and 41.5 N/m -/
theorem thermal_noise : |kB * 295 / 0.2 * 1e18 - 0.1427 ^ 2| < 1e-4 ∧ |kB * 295 / 41.5 * 1e18 - 0.0099 ^ 2| < 1e-6 := by
  unfold kB; constructor <;> (rw [abs_lt]; constructor <;> norm_num)

end

end WikiPhysics.AtomicForceMicroscope
