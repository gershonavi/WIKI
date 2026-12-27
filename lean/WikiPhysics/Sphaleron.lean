import Mathlib

/-!
# Sphaleron — ספלרון

* `pendulum_static`, `pendulum_unstable`: sin π = 0 and −cos-type second derivative at θ = π.
* `scaling_minimum`: a/(g²R) + b v²R ≥ 2√(ab) v/g, written as (x − y)² ≥ 0 with squares.
* `baryon_count`: 3 generations × 3 colours × 1/3 = 3, and 9 + 3 = 12 fermions.
* `tunnelling_exponent`: 4π/0.0338 lies between 371 and 372, more than 161·ln 10.
* `equilibrium_temperature`: 18 α_W⁵ M_P/17.15 between 5.5e11 and 5.8e11 GeV.
* `freeze_out_exponents`: 0.83·131.7 − 147.7 = −38.389.
* `sphaleron_energy`: from the measured W mass, E = 2 M_W B/α_W with B = 1.92 is between 9.12 and 9.14 TeV.

One experimental axiom: M_W = 80.3692 ± 0.0133 GeV (PDG 2024, published bar, quoted from memory).
α_W = 0.0338, B = 1.92 and the lattice fits are inputs. No sphaleron has been observed.
-/

namespace WikiPhysics.Sphaleron

noncomputable section

open Real

theorem pendulum_static (m g l : ℝ) : m * g * l * Real.sin π = 0 := by
  rw [Real.sin_pi, mul_zero]

theorem pendulum_unstable (m g l : ℝ) (h : 0 < m * g * l) : m * g * l * Real.cos π < 0 := by
  rw [Real.cos_pi]; linarith

theorem pendulum_height (m g l : ℝ) : m * g * l * (1 - Real.cos π) = 2 * (m * g * l) := by
  rw [Real.cos_pi]; ring

/-- with gauge energy p²/R and Higgs energy q²R the total is at least 2pq -/
theorem scaling_minimum (p q R : ℝ) (hR : 0 < R) : 2 * p * q ≤ p ^ 2 / R + q ^ 2 * R := by
  have e : p ^ 2 / R + q ^ 2 * R - 2 * p * q = (p - q * R) ^ 2 / R := by
    have := hR.ne'
    first | (field_simp; ring) | field_simp
  have n : 0 ≤ (p - q * R) ^ 2 / R := by positivity
  linarith

theorem baryon_count : (3 * 3 * (1 / 3) : ℚ) = 3 ∧ 3 * 3 + 3 = 12 := by
  constructor <;> norm_num

theorem tunnelling_exponent : (371 : ℝ) < 4 * π / 0.0338 ∧ 4 * π / 0.0338 < 372 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

theorem equilibrium_temperature :
    (5.5e11 : ℝ) < 18 * 0.0338 ^ 5 * 1.22e19 / 17.15 ∧
      18 * 0.0338 ^ 5 * 1.22e19 / 17.15 < (5.8e11 : ℝ) := by
  constructor <;> norm_num

theorem freeze_out_exponents : (0.83 : ℝ) * 131.7 - 147.7 = -38.389 := by norm_num

/-- W boson mass in GeV -/
axiom MW : ℝ
/-- PDG 2024: 80.3692 ± 0.0133 GeV -/
axiom MW_bar : |MW - 80.3692| ≤ 0.0133

/-- sphaleron energy in GeV -/
def Esph : ℝ := MW * (2 * 1.92 / 0.0338)

theorem sphaleron_energy : (9120 : ℝ) < Esph ∧ Esph < 9140 := by
  have h := abs_le.mp MW_bar
  have l : (80.3559 : ℝ) ≤ MW := by linarith [h.1]
  have u : MW ≤ (80.3825 : ℝ) := by linarith [h.2]
  unfold Esph
  constructor
  · refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right l (by norm_num)); norm_num
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right u (by norm_num)) ?_; norm_num

/-- the nominal proton–proton energy of the LHC, 13 600 GeV, exceeds the barrier -/
theorem below_lhc_energy : Esph < 13600 := by linarith [sphaleron_energy.2]

end

end WikiPhysics.Sphaleron
