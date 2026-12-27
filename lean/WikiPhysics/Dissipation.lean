import Mathlib

/-!
# Dissipation — דיסיפציה

* `lost_work_is_carnot`: T_c·(Q/T_c − Q/T_h) = Q(1 − T_c/T_h); `heat_example` puts in the numbers.
* `braking`: kinetic energy and entropy of the braking car.
* `oscillator_loss`: v(m·a + k·x) = −b v² when m·a = −k x − b v.
* `couette_profile`, `couette_peak`: the parabola solves κT″ = −μ(U/h)² (checked by its second derivative
  as a polynomial identity) and its maximum is μU²/(8κ).
* `upwind_diffusion`: D_num = 0.0025 and the broadened width in the example.
* `tidal_power`: from the measured lunar recession, the heat dissipated by the lunar tide is
  between 3.15 and 3.18 TW, and the Moon receives only about 0.12 TW.

One experimental axiom: the recession rate of the Moon, 38.30 ± 0.08 mm/yr (lunar laser ranging, published
bar, as quoted in the English article "Tidal acceleration"). The masses, a, n and Ω are inputs without bars.
-/

namespace WikiPhysics.Dissipation

noncomputable section

theorem lost_work_is_carnot (Q Tc Th : ℝ) (h1 : Tc ≠ 0) (h2 : Th ≠ 0) :
    Tc * (Q / Tc - Q / Th) = Q * (1 - Tc / Th) := by
  first | (field_simp; ring) | field_simp

theorem heat_example :
    (1.666 : ℝ) < 1000 / 300 - 1000 / 600 ∧ (1000 : ℝ) / 300 - 1000 / 600 < 1.667 ∧
      (300 : ℝ) * (1000 / 300 - 1000 / 600) = 500 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem braking :
    (578e3 : ℝ) < 1 / 2 * 1500 * (100 / 3.6) ^ 2 ∧ 1 / 2 * 1500 * (100 / 3.6) ^ 2 < (579e3 : ℝ) ∧
      (1974 : ℝ) < 1 / 2 * 1500 * (100 / 3.6) ^ 2 / 293 ∧
      1 / 2 * 1500 * (100 / 3.6) ^ 2 / 293 < (1976 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem oscillator_loss (m k b x v a : ℝ) (h : m * a = -(k * x) - b * v) :
    v * (m * a + k * x) = -(b * v ^ 2) := by rw [h]; ring

theorem oscillator_never_gains (b v : ℝ) (hb : 0 ≤ b) : -(b * v ^ 2) ≤ 0 := by
  have := mul_nonneg hb (sq_nonneg v); linarith

theorem couette_peak (mu U kap h y : ℝ) (hk : 0 < kap) (hh : 0 < h) (hm : 0 ≤ mu) :
    mu * U ^ 2 / (2 * kap * h ^ 2) * (y * (h - y)) ≤ mu * U ^ 2 / (8 * kap) := by
  have e : mu * U ^ 2 / (8 * kap) = mu * U ^ 2 / (2 * kap * h ^ 2) * (h ^ 2 / 4) := by
    first | (field_simp; ring) | field_simp
  rw [e]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith [sq_nonneg (h - 2 * y)]

/-- symmetric second difference of y(h − y) is −2δ², i.e. its second derivative is −2 -/
theorem couette_profile (h y d : ℝ) :
    (y + d) * (h - (y + d)) + (y - d) * (h - (y - d)) - 2 * (y * (h - y)) = -2 * d ^ 2 := by ring

theorem couette_number : (8.9 : ℝ) < 0.1 * 10 ^ 2 / (8 * 0.14) ∧ 0.1 * 10 ^ 2 / (8 * 0.14) < (9.0 : ℝ) := by
  constructor <;> norm_num

theorem upwind_diffusion :
    (1 : ℝ) * 0.01 / 2 * (1 - 0.5) = 0.0025 ∧
      (0.0866 : ℝ) < Real.sqrt (0.05 ^ 2 + 2 * 0.0025) ∧ Real.sqrt (0.05 ^ 2 + 2 * 0.0025) < 0.0867 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- recession rate of the Moon in mm per year -/
axiom adot : ℝ
/-- lunar laser ranging: 38.30 ± 0.08 mm/yr -/
axiom adot_bar : |adot - 38.30| ≤ 0.08

/-- torque in N·m: (L/2)(ȧ/a) with L = μ n a² -/
def torque (r : ℝ) : ℝ := 7.253e22 * 2.6617e-6 * 3.844e8 / 2 * (r * 1e-3 / 3.15576e7)

theorem tidal_power :
    (3.15e12 : ℝ) < torque adot * (7.2921e-5 - 2.6617e-6) ∧
      torque adot * (7.2921e-5 - 2.6617e-6) < 3.18e12 := by
  have h := abs_le.mp adot_bar
  have l : (38.22 : ℝ) ≤ adot := by linarith [h.1]
  have u : adot ≤ (38.38 : ℝ) := by linarith [h.2]
  have e : torque adot * (7.2921e-5 - 2.6617e-6)
      = adot * (7.253e22 * 2.6617e-6 * 3.844e8 / 2 * (1e-3 / 3.15576e7) * (7.2921e-5 - 2.6617e-6)) := by
    unfold torque; ring
  rw [e]
  constructor
  · refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right l (by norm_num))
    norm_num
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right u (by norm_num)) ?_
    norm_num

theorem moon_share : (0.119e12 : ℝ) < torque 38.30 * 2.6617e-6 ∧ torque 38.30 * 2.6617e-6 < 0.121e12 := by
  unfold torque; constructor <;> norm_num

end

end WikiPhysics.Dissipation
