import WikiPhysics.Basic

/-!
# Theoretical physics — פיזיקה תאורטית

* `moon_test`: 4π²R/T² for the Moon and g/(R/R_E)² (with the 1/81.3 mass correction) agree to 0.2%.
  Entered numbers: R = 3.844·10⁸ m, T = 27.3217 d, R_E = 6.371·10⁶ m, g = 9.80665 m/s².
* `binomial_bounds`: for 0 ≤ β² ≤ 1/4, (1 + β²/2 + 3β⁴/8)²(1−β²) ≤ 1 and the product is 1 up to β⁶ terms,
  i.e. the expansion of γ is correct to that order.
* `kinetic_example`: at β = 0.1, (γ − 1)/(β²/2) is between 1.0075 and 1.0076.
* `mercury_within_error_bar`: 6πGM/(ac²(1−e²)) per orbit, times 415.2 orbits per century, in arcseconds,
  lies in Clemence's 43.11 ± 0.45.
* `deflection_within_error_bar` / `newton_outside_error_bar`: 4GM/(c²R) = 1.75″ lies in the Principe value
  1.61 ± 0.30, half of it does not. The bar is the published probable error of 1919, recalled from the
  literature. (The Sobral value 1.98 ± 0.12 misses 1.75 by about two probable errors; see `sobral_outside`.)
* `hydrogen_red`: 1239.84/(13.606·5/36) is between 656 and 657 nm.
Not checked: the derivation of the relativistic formulas and the pendulum series.
-/

namespace WikiPhysics.TheoreticalPhysics

noncomputable section

open Real

lemma pi_lo : (3.1415 : ℝ) < π := by have := Real.pi_gt_d4; linarith
lemma pi_hi : π < (3.1416 : ℝ) := Real.pi_lt_d4

theorem moon_test :
    0.998 * (9.80665 * (6.371 / 384.4) ^ 2 * (1 + 1 / 81.3)) < 4 * π ^ 2 * 384400000 / 2360595 ^ 2 ∧
      4 * π ^ 2 * 384400000 / 2360595 ^ 2 < 9.80665 * (6.371 / 384.4) ^ 2 * (1 + 1 / 81.3) := by
  have q1 : (9.869 : ℝ) < π ^ 2 := by nlinarith [pi_lo]
  have q2 : π ^ 2 < (9.870 : ℝ) := by nlinarith [pi_hi, pi_lo]
  have eq : 4 * π ^ 2 * 384400000 / 2360595 ^ 2 = π ^ 2 * (4 * 384400000 / 2360595 ^ 2) := by ring
  have k1 : (0.00027592 : ℝ) < 4 * 384400000 / 2360595 ^ 2 := by norm_num
  have k2 : 4 * 384400000 / 2360595 ^ 2 < (0.00027594 : ℝ) := by norm_num
  have a1 : 0.998 * (9.80665 * (6.371 / 384.4) ^ 2 * (1 + 1 / 81.3)) < (0.0027220 : ℝ) := by norm_num
  have a2 : (0.0027269 : ℝ) < 9.80665 * (6.371 / 384.4) ^ 2 * (1 + 1 / 81.3) := by norm_num
  rw [eq]
  constructor <;> nlinarith

theorem binomial_bounds (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1 / 4) :
    (1 + x / 2 + 3 * x ^ 2 / 8) ^ 2 * (1 - x) ≤ 1 ∧
      1 - x ^ 3 ≤ (1 + x / 2 + 3 * x ^ 2 / 8) ^ 2 * (1 - x) := by
  have e : (1 + x / 2 + 3 * x ^ 2 / 8) ^ 2 * (1 - x)
      = 1 - x ^ 3 * (5 / 8 + 15 * x / 64 + 9 * x ^ 2 / 64) := by ring
  have h3 : 0 ≤ x ^ 3 := by positivity
  have hx2 : x ^ 2 ≤ 1 / 16 := by nlinarith
  have b0 : 0 ≤ 5 / 8 + 15 * x / 64 + 9 * x ^ 2 / 64 := by positivity
  have b1 : 5 / 8 + 15 * x / 64 + 9 * x ^ 2 / 64 ≤ 1 := by linarith
  have p0 := mul_nonneg h3 b0
  have p1 := mul_le_mul_of_nonneg_left b1 h3
  rw [e]
  constructor <;> linarith

theorem kinetic_example :
    (1.0075 : ℝ) < (1 / Real.sqrt (1 - 0.1 ^ 2) - 1) / (0.1 ^ 2 / 2) ∧
      (1 / Real.sqrt (1 - 0.1 ^ 2) - 1) / (0.1 ^ 2 / 2) < (1.0076 : ℝ) := by
  have s1 : (0.99498743 : ℝ) < Real.sqrt (1 - 0.1 ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt (1 - 0.1 ^ 2) < 0.99498744 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have a1 : (1.0050378 : ℝ) < 1 / Real.sqrt (1 - 0.1 ^ 2) := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  have a2 : 1 / Real.sqrt (1 - 0.1 ^ 2) < (1.0050379 : ℝ) := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

/-- Excess perihelion advance of Mercury, arcsec per century (Clemence 1947). -/
axiom mercury : ℝ
axiom mercury_bar : 43.11 - 0.45 ≤ mercury ∧ mercury ≤ 43.11 + 0.45

/-- 6πGM/(ac²(1−e²)) · 415.2 orbits · 206264.8 arcsec/rad. -/
def mercuryGR : ℝ :=
  π * (6 * 1.32712e20 / (5.7909e10 * c ^ 2 * (1 - 0.20563 ^ 2)) * 415.2 * 206264.8)

theorem mercury_within_error_bar : 43.11 - 0.45 ≤ mercuryGR ∧ mercuryGR ≤ 43.11 + 0.45 := by
  have k1 : (13.67 : ℝ) < 6 * 1.32712e20 / (5.7909e10 * c ^ 2 * (1 - 0.20563 ^ 2)) * 415.2 * 206264.8 := by
    unfold c; norm_num
  have k2 : 6 * 1.32712e20 / (5.7909e10 * c ^ 2 * (1 - 0.20563 ^ 2)) * 415.2 * 206264.8 < (13.69 : ℝ) := by
    unfold c; norm_num
  unfold mercuryGR
  constructor <;> nlinarith [pi_lo, pi_hi]

/-- Light deflection at the solar limb, arcsec, Principe 1919. -/
axiom principe : ℝ
axiom principe_bar : 1.61 - 0.30 ≤ principe ∧ principe ≤ 1.61 + 0.30

def deflectionGR : ℝ := 4 * 1.32712e20 / (c ^ 2 * 6.957e8) * 206264.8

theorem deflection_within_error_bar :
    1.61 - 0.30 ≤ deflectionGR ∧ deflectionGR ≤ 1.61 + 0.30 := by
  unfold deflectionGR c; constructor <;> norm_num

theorem newton_outside_error_bar : deflectionGR / 2 < 1.61 - 0.30 := by
  unfold deflectionGR c; norm_num

theorem sobral_outside : deflectionGR < 1.98 - 0.12 ∧ 1.98 - 2 * 0.12 < deflectionGR := by
  unfold deflectionGR c; constructor <;> norm_num

theorem hydrogen_red :
    (656 : ℝ) < 1239.84 / (13.606 * (1 / 4 - 1 / 9)) ∧
      1239.84 / (13.606 * (1 / 4 - 1 / 9)) < (657 : ℝ) := by
  constructor <;> norm_num

end

end WikiPhysics.TheoreticalPhysics
