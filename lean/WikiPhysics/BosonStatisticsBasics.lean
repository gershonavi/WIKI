import Mathlib

/-!
# Boson — בוזון

* `exchange_sign`: c² = 1 forces c = 1 or c = −1 (over ℂ).
* `pauli`: ψ = −ψ forces ψ = 0.
* `counting`: two particles in two states: 4, 3 and 1 arrangements.
* `bose_mean`: (1 − x)·x/(1 − x)² = x/(1 − x), and with x = 1/E this is 1/(E − 1).
* `geometric`: Σ xⁿ = 1/(1 − x) for 0 ≤ x < 1 (Mathlib).
* `hong_ou_mandel`: 1/√2·1/√2 + (i/√2)(i/√2) = 0.
* `helium_ideal_gas_excluded`: the ideal-gas condensation temperature of liquid helium, given to lie between
  3.0 and 3.3 K, is incompatible with the measured lambda point (axiom 2.1768 K; OUR bar ±0.001 K): the interactions
  matter. The prefactor 3.3125 = 2π/ζ(3/2)^{2/3} is entered as a number, and n^{2/3} through its cube.
* `ranges`: ħ/(mc) for the W and the pion; `bosons_in_SM`; `composite`: parity of the number of fermions.
-/

namespace WikiPhysics.BosonStatisticsBasics

theorem exchange_sign (c : ℂ) (h : c ^ 2 = 1) : c = 1 ∨ c = -1 := by
  have h1 : (c - 1) * (c + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h1 with h2 | h2
  · left; linear_combination h2
  · right; linear_combination h2

theorem pauli (ψ : ℂ) (h : ψ = -ψ) : ψ = 0 := by
  have h2 : (2 : ℂ) * ψ = 0 := by linear_combination h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · norm_num at h3
  · exact h3

theorem counting : 2 ^ 2 = 4 ∧ Nat.choose (2 + 2 - 1) 2 = 3 ∧ Nat.choose 2 2 = 1 := by decide

theorem bose_mean (x : ℝ) (hx : x < 1) : (1 - x) * (x / (1 - x) ^ 2) = x / (1 - x) := by
  have h : (1 - x) ≠ 0 := by linarith
  rw [pow_two, mul_div_assoc', mul_div_mul_left _ _ h]

theorem bose_distribution (E : ℝ) (hE : 1 < E) : (1 / E) / (1 - 1 / E) = 1 / (E - 1) := by
  have h0 : E ≠ 0 := by linarith
  have e : 1 - 1 / E = (E - 1) / E := by rw [sub_div, div_self h0]
  rw [e, div_div_div_cancel_right₀ h0]

theorem geometric (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) : ∑' n : ℕ, x ^ n = (1 - x)⁻¹ :=
  tsum_geometric_of_lt_one h0 h1

/-- the two amplitudes for the photons to leave by different ports, with s = 1/√2 -/
theorem hong_ou_mandel (s : ℂ) : s * s + (Complex.I * s) * (Complex.I * s) = 0 := by
  linear_combination s ^ 2 * Complex.I_sq

/-- measured lambda point of helium-4, K -/
axiom lambdaPoint : ℝ
axiom lambdaPoint_bar : |lambdaPoint - 2.1768| ≤ 0.001

/-- n^{2/3} for n = 21.8 nm⁻³: a number q > 0 with q³ = n² lies between 7.80 and 7.81 nm⁻² -/
theorem helium_density_power (q : ℝ) (hq : 0 < q) (h : q ^ 3 = 21.8 ^ 2) : 7.80 < q ∧ q < 7.81 := by
  constructor
  · by_contra hc
    push_neg at hc
    have h4 : q ^ 3 ≤ 7.80 ^ 3 := pow_le_pow_left₀ hq.le hc 3
    have h5 : (7.80 : ℝ) ^ 3 < 21.8 ^ 2 := by norm_num
    linarith
  · by_contra hc
    push_neg at hc
    have h4 : (7.81 : ℝ) ^ 3 ≤ q ^ 3 := pow_le_pow_left₀ (by norm_num) hc 3
    have h5 : (21.8 : ℝ) ^ 2 < 7.81 ^ 3 := by norm_num
    linarith

/-- ħ²/(M k_B) for helium-4 is 0.12119 K·nm² -/
theorem helium_prefactor :
    (0.1211 : ℝ) < 1.0545718e-34 ^ 2 / (6.6465e-27 * 1.380649e-23) * 1e18 ∧
      1.0545718e-34 ^ 2 / (6.6465e-27 * 1.380649e-23) * 1e18 < (0.1213 : ℝ) := by
  constructor <;> norm_num

theorem helium_ideal_gas_excluded (q : ℝ) (hq : 0 < q) (h : q ^ 3 = 21.8 ^ 2) :
    3.1 < 3.3125 * 0.1211 * q ∧ 0.9 < |3.3125 * 0.1211 * q - lambdaPoint| := by
  have h1 := (helium_density_power q hq h).1
  have h2 := abs_le.mp lambdaPoint_bar
  constructor
  · linarith
  · rw [lt_abs]
    left
    linarith [h2.2]

theorem ranges :
    (0.00245 : ℝ) < 0.1973 / 80.4 ∧ (0.1973 : ℝ) / 80.4 < 0.00246 ∧
      (1.41 : ℝ) < 0.1973 / 0.1396 ∧ (0.1973 : ℝ) / 0.1396 < 1.42 := by norm_num

theorem bosons_in_SM : 1 + 8 + 2 + 1 + 1 = 13 := by norm_num

theorem composite : (-1 : ℤ) ^ 2 = 1 ∧ (-1 : ℤ) ^ 3 = -1 ∧ (-1 : ℤ) ^ 6 = 1 ∧ (-1 : ℤ) ^ 5 = -1 := by norm_num

end WikiPhysics.BosonStatisticsBasics
