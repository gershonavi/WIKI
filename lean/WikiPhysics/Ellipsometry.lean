import Mathlib

/-!
# Ellipsometry — אליפסומטריה

* `numerator_minus`, `numerator_plus`, `ratio_identity`, `inversion`: the algebra that turns
  ρ = r_p/r_s into ε = s²·(1 + (s²/c²)·((1 − ρ)/(1 + ρ))²) for a bare isotropic substrate (over ℂ).
* `silicon_q`, `silicon_rp`, `silicon_rs`: the worked numbers for n = 3.882 at 70°
  (sin² 70° = 0.88302 and cos 70° = 0.34202 are entered as decimals, not derived).
* `silicon_inverse`: from ρ = −0.18663 back to ε ≈ 15.07.
* `drude_slope`: the first-order shift of Δ is between 0.0499 and 0.0501 rad per nm of SiO₂.
* `thickness_period`: D = λ/(2√(n₁² − s²)) between 284.1 and 284.3 nm.
* `rotating_analyzer`: the intensity of a rotating-analyzer instrument, as an identity.

No experimental axiom: the refractive indices 3.882 (Si) and 1.457 (SiO₂) are typical handbook values used
as inputs. The first-order Drude expansion itself is not proved here, only evaluated.
-/

namespace WikiPhysics.Ellipsometry

noncomputable section

open Real

theorem numerator_minus (e c q : ℂ) :
    (e * c + q) * (c - q) - (e * c - q) * (c + q) = 2 * q * c * (1 - e) := by ring

theorem numerator_plus (e c q s : ℂ) (hq : q ^ 2 = e - s ^ 2) (hc : c ^ 2 = 1 - s ^ 2) :
    (e * c + q) * (c - q) + (e * c - q) * (c + q) = 2 * s ^ 2 * (1 - e) := by
  have : (e * c + q) * (c - q) + (e * c - q) * (c + q) = 2 * e * c ^ 2 - 2 * q ^ 2 := by ring
  rw [this, hq, hc]; ring

/-- with N₋ = 2qc(1−ε) and N₊ = 2s²(1−ε) the factor 1 − ε cancels -/
theorem ratio_identity (e c q s : ℂ) (he : 1 - e ≠ 0) (hs : s ≠ 0) :
    (2 * q * c * (1 - e)) / (2 * s ^ 2 * (1 - e)) = q * c / s ^ 2 := by
  rw [mul_div_mul_right _ _ he]
  rw [show 2 * q * c = 2 * (q * c) by ring]
  exact mul_div_mul_left _ _ two_ne_zero

theorem inversion (e c q s : ℂ) (hc0 : c ≠ 0) (hs : s ≠ 0) (hq : q ^ 2 = e - s ^ 2) :
    s ^ 2 * (1 + s ^ 2 / c ^ 2 * (q * c / s ^ 2) ^ 2) = e := by
  have h : s ^ 2 * (1 + s ^ 2 / c ^ 2 * (q * c / s ^ 2) ^ 2) = s ^ 2 + q ^ 2 := by
    first | (field_simp; ring) | field_simp
  rw [h, hq]; ring

theorem silicon_q :
    (3.7665 : ℝ) < Real.sqrt (3.882 ^ 2 - 0.88302) ∧ Real.sqrt (3.882 ^ 2 - 0.88302) < 3.7666 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem silicon_rp :
    |((3.882 : ℝ) ^ 2 * 0.34202 - 3.76655) / (3.882 ^ 2 * 0.34202 + 3.76655) - 0.1556| < 1e-4 := by
  rw [abs_lt]; constructor <;> norm_num

theorem silicon_rs :
    |((0.34202 : ℝ) - 3.76655) / (0.34202 + 3.76655) + 0.8335| < 1e-4 := by
  rw [abs_lt]; constructor <;> norm_num

theorem silicon_inverse :
    |(0.88302 : ℝ) * (1 + 0.88302 / 0.34202 ^ 2 * ((1 + 0.18663) / (1 - 0.18663)) ^ 2) - 15.07| < 0.01 := by
  rw [abs_lt]; constructor <;> norm_num

def matFactor : ℝ := 15.070 * 1.1228 * 12.947 / (2.1228 * 14.070 * (15.070 * 0.34202 ^ 2 - 0.88302))

theorem matFactor_bounds : (8.33 : ℝ) < matFactor ∧ matFactor < 8.34 := by
  unfold matFactor; constructor <;> norm_num

theorem drude_slope :
    (0.0499 : ℝ) < 4 * π / 632.8 * 0.34202 * 0.88302 * matFactor ∧
      4 * π / 632.8 * 0.34202 * 0.88302 * matFactor < 0.0501 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  obtain ⟨m1, m2⟩ := matFactor_bounds
  have e : 4 * π / 632.8 * 0.34202 * 0.88302 * matFactor
      = (4 / 632.8 * 0.34202 * 0.88302) * (π * matFactor) := by ring
  have l : (3.1415 : ℝ) * 8.33 < π * matFactor := by nlinarith
  have u : π * matFactor < (3.1416 : ℝ) * 8.34 := by nlinarith
  rw [e]
  constructor <;> nlinarith

theorem thickness_period :
    (284.1 : ℝ) < 632.8 / (2 * Real.sqrt (1.457 ^ 2 - 0.88302)) ∧
      632.8 / (2 * Real.sqrt (1.457 ^ 2 - 0.88302)) < 284.3 := by
  have a : (1.1134 : ℝ) < Real.sqrt (1.457 ^ 2 - 0.88302) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have b : Real.sqrt (1.457 ^ 2 - 0.88302) < 1.1136 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor
  · rw [lt_div_iff₀ (by linarith)]; nlinarith
  · rw [div_lt_iff₀ (by linarith)]; nlinarith

/-- |x·cosP·cosA + (y)·sinP·sinA|² with r_p = X + iY (relative to r_s = 1):
the constant, cos 2A and sin 2A parts. -/
theorem rotating_analyzer (X Y p s A : ℝ) :
    2 * ((X * p * Real.cos A + s * Real.sin A) ^ 2 + (Y * p * Real.cos A) ^ 2)
      = ((X ^ 2 + Y ^ 2) * p ^ 2 + s ^ 2) + ((X ^ 2 + Y ^ 2) * p ^ 2 - s ^ 2) * Real.cos (2 * A)
        + 2 * X * p * s * Real.sin (2 * A) := by
  rw [Real.cos_two_mul, Real.sin_two_mul]
  have h := Real.sin_sq_add_cos_sq A
  have h' : Real.sin A ^ 2 = 1 - Real.cos A ^ 2 := by linarith
  linear_combination (2 * s ^ 2) * h'

end

end WikiPhysics.Ellipsometry
