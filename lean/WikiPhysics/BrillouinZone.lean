import Mathlib

/-!
# Brillouin zone — אזור ברילואן

* `equivalent_waves`: cos((k + 2πm/a)·n·a) = cos(k·n·a) for all integers m, n: waves that differ by a
  reciprocal-lattice vector agree at every atom.
* `zone_boundary`: in any real inner-product space, |k| = |k − G| iff k·G = |G|²/2 (the Bragg condition).
* `first_zone_shortest`: k is at least as close to 0 as to G iff k·G ≤ |G|²/2.
* `states_per_zone`: (2π/a)/(2π/(Na)) = N.
* `two_wave_gap`: the two eigenvalue equations at the zone boundary; `two_wave_general`: the general formula
  solves (ε₁ − E)(ε₂ − E) = V²; `two_wave_example`: ε = 4.178 eV, V = 0.5 eV at k = 0.9π/a gives E between
  3.24 and 3.25 eV.
* `square_two_electrons`: π² < 4π < 2π², i.e. the free circle with two electrons per cell passes the middle
  of the edge but not the corner.
* `copper_ratio`: (k_F/ΓL)³ = 4/(√3π), and it lies between 0.902³ and 0.904³.
Not checked: the shapes of the three-dimensional zones and the equal-volume argument.
No experimental axiom: the numbers are geometric, or parameters of an illustrative potential.
-/

namespace WikiPhysics.BrillouinZone

noncomputable section

open Real

theorem equivalent_waves (k a : ℝ) (ha : a ≠ 0) (m n : ℤ) :
    Real.cos ((k + 2 * π * m / a) * (n * a)) = Real.cos (k * (n * a)) := by
  have e : (k + 2 * π * m / a) * (n * a) = k * (n * a) + ((m * n : ℤ) : ℝ) * (2 * π) := by
    push_cast
    first | (field_simp; ring) | field_simp
  rw [e, Real.cos_add_int_mul_two_pi]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem zone_boundary (k G : V) : ‖k‖ ^ 2 = ‖k - G‖ ^ 2 ↔ inner ℝ k G = ‖G‖ ^ 2 / 2 := by
  rw [norm_sub_sq_real]
  constructor <;> intro h <;> linarith

theorem first_zone_shortest (k G : V) : ‖k‖ ^ 2 ≤ ‖k - G‖ ^ 2 ↔ inner ℝ k G ≤ ‖G‖ ^ 2 / 2 := by
  rw [norm_sub_sq_real]
  constructor <;> intro h <;> linarith

theorem states_per_zone (a N : ℝ) (ha : a ≠ 0) (hN : N ≠ 0) :
    (2 * π / a) / (2 * π / (N * a)) = N := by
  have := Real.pi_ne_zero
  field_simp

theorem two_wave_gap (ε V : ℝ) :
    (ε - (ε + V)) ^ 2 = V ^ 2 ∧ (ε - (ε - V)) ^ 2 = V ^ 2 ∧ (ε + V) - (ε - V) = 2 * V := by
  refine ⟨by ring, by ring, by ring⟩

theorem two_wave_general (e1 e2 V s : ℝ) (hs : s ^ 2 = ((e1 - e2) / 2) ^ 2 + V ^ 2) :
    (e1 - ((e1 + e2) / 2 - s)) * (e2 - ((e1 + e2) / 2 - s)) = V ^ 2 := by
  have : (e1 - ((e1 + e2) / 2 - s)) * (e2 - ((e1 + e2) / 2 - s)) = s ^ 2 - ((e1 - e2) / 2) ^ 2 := by ring
  rw [this, hs]; ring

theorem two_wave_example :
    (3.24 : ℝ) < 4.178 * (0.9 ^ 2 + 1.1 ^ 2) / 2
        - Real.sqrt ((4.178 * (0.9 ^ 2 - 1.1 ^ 2) / 2) ^ 2 + 0.5 ^ 2) ∧
      4.178 * (0.9 ^ 2 + 1.1 ^ 2) / 2
        - Real.sqrt ((4.178 * (0.9 ^ 2 - 1.1 ^ 2) / 2) ^ 2 + 0.5 ^ 2) < (3.25 : ℝ) := by
  have s1 : (0.973 : ℝ) < Real.sqrt ((4.178 * (0.9 ^ 2 - 1.1 ^ 2) / 2) ^ 2 + 0.5 ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt ((4.178 * (0.9 ^ 2 - 1.1 ^ 2) / 2) ^ 2 + 0.5 ^ 2) < 0.975 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

theorem square_two_electrons : π ^ 2 < 4 * π ∧ 4 * π < 2 * π ^ 2 := by
  have p1 := Real.pi_gt_three
  have p2 := Real.pi_le_four
  have p3 : π < 3.1416 := Real.pi_lt_d4
  constructor <;> nlinarith

theorem copper_ratio :
    12 * π ^ 2 / (Real.sqrt 3 * π) ^ 3 = 4 / (Real.sqrt 3 * π) ∧
      (0.902 : ℝ) ^ 3 < 4 / (Real.sqrt 3 * π) ∧ 4 / (Real.sqrt 3 * π) < 0.904 ^ 3 := by
  have hp := Real.pi_pos
  have hs : (0 : ℝ) < Real.sqrt 3 := by positivity
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s1 : (1.732 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt 3 < 1.7321 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have p1 : (3.1415 : ℝ) < π := by have := Real.pi_gt_d4; linarith
  have p2 : π < 3.1416 := Real.pi_lt_d4
  have q1 : (5.441 : ℝ) < Real.sqrt 3 * π := by nlinarith
  have q2 : Real.sqrt 3 * π < 5.442 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [div_eq_div_iff (by positivity) (by positivity)]
    have : (Real.sqrt 3 * π) ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 * π ^ 3 := by ring
    rw [this, h3]; ring
  · rw [lt_div_iff₀ (by linarith)]
    have : (0.902 : ℝ) ^ 3 * 5.442 < 4 := by norm_num
    nlinarith
  · rw [div_lt_iff₀ (by linarith)]
    have : (4 : ℝ) < 0.904 ^ 3 * 5.441 := by norm_num
    nlinarith

end

end WikiPhysics.BrillouinZone
