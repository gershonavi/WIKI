import WikiPhysics.Basic

/-!
# Thermal de Broglie wavelength (אורך גל תרמי)

`lamSq m T = h²/(2π m k_B T)` is the square of the thermal wavelength. All numbers are proved through squares or sixth powers,
so no square roots are needed.

Exact statements:
* `box_partition`: the Gaussian integral over the levels of a box gives `Z² = L²/λ²`;
* `correlation_width`: `m k T/(2ħ²) = π/λ²`; `energy_kT`: a particle of energy `k_B T` has wavelength² `π λ²`;
* `scaled_temperature`: `λ²(T/k) = k λ²(T)`, the reason for the terms `k^{-3/2}` in the condensation sum;
* numbers: electron, H₂, O₂, rubidium at 170 nK, air, argon, copper, neutron.

Experiment (axiom):
* `rhoC`: critical phase-space density of a uniform Bose gas, 2.0 ± 0.2 (Schmidutz et al., arXiv 1309.1441) with stated systematic
  errors of 10 % (atom number) and 20 % (volume). The bar used here, ±0.8, is the linear sum of the three and is OURS.
  `bose_within_error_bar`: the ideal-gas 2.612 and the finite-size 2.4 are inside. `one_per_cell_outside`: the rule of thumb nλ³ = 1 is outside.

Not checked: the value 2.612 of the infinite sum, the logarithm in the entropy of argon, the general power-law formula.
Masses other than the electron's are handbook values.
-/

namespace WikiPhysics.ThermalWavelength

noncomputable section

open Real

def lamSq (m T : ℝ) : ℝ := h ^ 2 / (2 * π * m * kB * T)

/-- `Z = ½ √(π/α)` with `α = h²/(8 m L² k T)`: its square is `L²/λ²`. -/
theorem box_partition (h m L k T p : ℝ) (hh : h ≠ 0) (hm : m ≠ 0) (hL : L ≠ 0) (hk : k ≠ 0) (hT : T ≠ 0) :
    1 / 4 * (p / (h ^ 2 / (8 * m * L ^ 2 * k * T))) = L ^ 2 * (2 * p * m * k * T) / h ^ 2 := by
  field_simp
  try ring

theorem gaussian (a : ℝ) : ∫ x : ℝ, exp (-a * x ^ 2) = sqrt (π / a) := integral_gaussian a

theorem correlation_width (h m k T p : ℝ) (hh : h ≠ 0) (hp : p ≠ 0) (hm : m ≠ 0) (hk : k ≠ 0) (hT : T ≠ 0) :
    m * k * T / (2 * (h / (2 * p)) ^ 2) = p / (h ^ 2 / (2 * p * m * k * T)) := by
  field_simp
  try ring

theorem energy_kT (h m k T p : ℝ) (hp : p ≠ 0) (hm : m ≠ 0) (hk : k ≠ 0) (hT : T ≠ 0) :
    h ^ 2 / (2 * m * (k * T)) = p * (h ^ 2 / (2 * p * m * k * T)) := by
  field_simp

theorem scaled_temperature (m T k : ℝ) (hk : k ≠ 0) (hm : m ≠ 0) (hT : T ≠ 0) : lamSq m (T / k) = k * lamSq m T := by
  have h1 : kB ≠ 0 := by unfold kB; norm_num
  have h2 : π ≠ 0 := Real.pi_ne_zero
  unfold lamSq
  field_simp

/-- bounds of `lamSq` from bounds of π -/
theorem lam_bounds (m T lo hi : ℝ) (hm : 0 < m) (hT : 0 < T)
    (h1 : lo * (2 * 3.1416 * m * kB * T) < h ^ 2) (h2 : h ^ 2 < hi * (2 * 3.1415 * m * kB * T))
    (hlo : 0 < lo) (hhi : 0 < hi) : lo < lamSq m T ∧ lamSq m T < hi := by
  have hk : 0 < kB := by unfold kB; norm_num
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hD : 0 < 2 * π * m * kB * T := by positivity
  have hq : 0 < 2 * m * kB * T := by positivity
  unfold lamSq
  constructor
  · rw [lt_div_iff₀ hD]
    have : lo * (2 * m * kB * T) * π < lo * (2 * m * kB * T) * 3.1416 := by
      apply mul_lt_mul_of_pos_left p2; positivity
    nlinarith
  · rw [div_lt_iff₀ hD]
    have : hi * (2 * m * kB * T) * 3.1415 < hi * (2 * m * kB * T) * π := by
      apply mul_lt_mul_of_pos_left p1; positivity
    nlinarith

theorem electron : (4.317e-9 : ℝ) ^ 2 < lamSq 9.10938e-31 298 ∧ lamSq 9.10938e-31 298 < (4.319e-9 : ℝ) ^ 2 := by
  apply lam_bounds <;> norm_num [h, kB]

theorem hydrogen : (7.12e-11 : ℝ) ^ 2 < lamSq 3.3474e-27 298 ∧ lamSq 3.3474e-27 298 < (7.13e-11 : ℝ) ^ 2 := by
  apply lam_bounds <;> norm_num [h, kB]

theorem oxygen : (1.78e-11 : ℝ) ^ 2 < lamSq 5.3135e-26 298 ∧ lamSq 5.3135e-26 298 < (1.79e-11 : ℝ) ^ 2 := by
  apply lam_bounds <;> norm_num [h, kB]

theorem rubidium : (4.54e-7 : ℝ) ^ 2 < lamSq 1.4432e-25 1.7e-7 ∧ lamSq 1.4432e-25 1.7e-7 < (4.55e-7 : ℝ) ^ 2 := by
  apply lam_bounds <;> norm_num [h, kB]

theorem neutron : (1.015e-10 : ℝ) ^ 2 < lamSq 1.67493e-27 293 ∧ lamSq 1.67493e-27 293 < (1.017e-10 : ℝ) ^ 2 := by
  apply lam_bounds <;> norm_num [h, kB]

/-- rubidium at 400 nK has the wavelength (297 nm) at which 1e14 atoms per cm³ give 2.612 -/
theorem rubidium_threshold : (2.95e-7 : ℝ) ^ 2 < lamSq 1.4432e-25 4e-7 ∧ lamSq 1.4432e-25 4e-7 < (2.97e-7 : ℝ) ^ 2 ∧
    (2.56 : ℝ) < 1e20 * 2.95e-7 ^ 3 ∧ (1e20 : ℝ) * 2.97e-7 ^ 3 < 2.63 := by
  have k := (by apply lam_bounds <;> norm_num [h, kB] :
    (2.95e-7 : ℝ) ^ 2 < lamSq 1.4432e-25 4e-7 ∧ lamSq 1.4432e-25 4e-7 < (2.97e-7 : ℝ) ^ 2)
  exact ⟨k.1, k.2, by norm_num, by norm_num⟩

/-- particles per cubic wavelength, with the rounded wavelengths of the article -/
theorem cells : (1.6e-7 : ℝ) < 2.46e25 * 1.91e-11 ^ 3 ∧ (2.46e25 : ℝ) * 1.91e-11 ^ 3 < 1.8e-7 ∧
    (6700 : ℝ) < 8.49e28 * 4.30e-9 ^ 3 ∧ (8.49e28 : ℝ) * 4.30e-9 ^ 3 < 6800 ∧
    (0.22 : ℝ) < 2.5e18 * 4.54e-7 ^ 3 ∧ (2.5e18 : ℝ) * 4.54e-7 ^ 3 < 0.24 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- helium vapour at 4.2 K and one atmosphere: the exchange correction is 2.4 %; 2^(5/2) = √32 lies between 5.65 and 5.66 -/
theorem helium_vapour : (0.134 : ℝ) < 101325 / (1.380649e-23 * 4.2) * 4.26e-10 ^ 3 ∧
    (101325 : ℝ) / (1.380649e-23 * 4.2) * 4.26e-10 ^ 3 < 0.136 ∧ (5.65 : ℝ) ^ 2 < 2 ^ 5 ∧ (2 : ℝ) ^ 5 < 5.66 ^ 2 ∧
    (0.0236 : ℝ) < 0.134 / 5.66 ∧ (0.136 : ℝ) / 5.65 < 0.0241 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- adiabatic expansion: `T³ V²` constant leaves `(n λ³)² ∝ 1/(V² T³)` unchanged -/
theorem adiabatic (V₁ V₂ T₁ T₂ : ℝ) (h : T₁ ^ 3 * V₁ ^ 2 = T₂ ^ 3 * V₂ ^ 2) :
    1 / (V₁ ^ 2 * T₁ ^ 3) = 1 / (V₂ ^ 2 * T₂ ^ 3) := by
  rw [mul_comm (V₁ ^ 2), mul_comm (V₂ ^ 2), h]

/-! ## Uniform Bose gas -/

axiom rhoC : ℝ
axiom rhoC_bar : (pm 2.0 0.8).mem rhoC

theorem bose_within_error_bar : (pm 2.0 0.8).mem 2.612 ∧ (pm 2.0 0.8).mem 2.4 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num

theorem one_per_cell_outside : (1 : ℝ) < rhoC := by
  have h1 : (2.0 - 0.8 : ℝ) ≤ rhoC := rhoC_bar.1
  linarith

end

end WikiPhysics.ThermalWavelength
