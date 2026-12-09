import WikiPhysics.Basic

/-!
# Salvatore Pais — order-of-magnitude checks

* Experimental axiom: Double Pulsar PSR J0737−3039A/B, intrinsic orbital decay over the GR (quadrupole) prediction,
  Ṗ_b^int / Ṗ_b^GR = 0.999963 ± 0.000063 (M. Kramer et al., Phys. Rev. X 11, 041050 (2021)).
* Theory: the quadrupole formula of general relativity predicts the ratio 1 — inside.
* Excluded: no gravitational radiation (ratio 0) and a factor-of-two error in the quadrupole coefficient.
* Worked numbers: the eccentricity enhancement f(e), the power of a 500 t laboratory beam (≈ 3.6 × 10⁻²⁹ W),
  the field of 1 C on a 1 m sphere versus the breakdown of air, and the bubble-detachment diameter
  from Pais's doctoral topic (Tate balance).
-/

namespace WikiPhysics.SalvatorePais

axiom ratio : ℝ
axiom ratio_measured : (pm 0.999963 0.000063).mem ratio

def ratio_GR : ℝ := 1

theorem quadrupole_within_error_bar : (pm 0.999963 0.000063).mem ratio_GR := by
  constructor <;> norm_num [ratio_GR]

theorem no_radiation_excluded : ¬ (pm 0.999963 0.000063).mem 0 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem factor_two_excluded : ¬ (pm 0.999963 0.000063).mem 2 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Peters–Mathews enhancement for e = 0.0877775: (1 + 73/24 e² + 37/96 e⁴)/(1 − e²)^{7/2} ∈ (1.0515, 1.0516).
We check the squared form to avoid the half-integer power: f² (1 − e²)⁷ = (1 + …)². -/
theorem enhancement :
    (1.0515 : ℝ) ^ 2 * (1 - 0.0877775 ^ 2) ^ 7 < (1 + 73 / 24 * 0.0877775 ^ 2 + 37 / 96 * 0.0877775 ^ 4) ^ 2 ∧
    (1 + 73 / 24 * 0.0877775 ^ 2 + 37 / 96 * 0.0877775 ^ 4) ^ 2 < (1.0516 : ℝ) ^ 2 * (1 - 0.0877775 ^ 2) ^ 7 := by
  constructor <;> norm_num

/-- (32/5) G/c⁵ ∈ (1.763, 1.765) × 10⁻⁵². -/
theorem quadrupole_coefficient :
    (1.763e-52 : ℝ) < 32 / 5 * 6.67430e-11 / 299792458 ^ 5 ∧
    32 / 5 * 6.67430e-11 / 299792458 ^ 5 < (1.765e-52 : ℝ) := by
  constructor
  · rw [lt_div_iff₀ (by positivity)]; norm_num
  · rw [div_lt_iff₀ (by positivity)]; norm_num

/-- A 500 t, 20 m beam spun at 30 rad/s: P = (32/5)(G/c⁵) I² ω⁶ < 10⁻²⁸ W. -/
theorem beam_power : 32 / 5 * 6.67430e-11 / 299792458 ^ 5 * (5e5 * 20 ^ 2 / 12) ^ 2 * 30 ^ 6 < (1e-28 : ℝ) := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; norm_num

/-- 1 C on a 1 m sphere: E = kQ/R² ≈ 9 × 10⁹ V/m, more than 2000 times the 3 × 10⁶ V/m breakdown field of air. -/
theorem coulomb_sphere : 2000 * (3e6 : ℝ) < 8.9875517923e9 * 1 / 1 ^ 2 := by norm_num

/-- Tate balance for water and air, 1 mm nozzle: d³ = 6 d_n σ/(Δρ g); d ∈ (3.53, 3.54) mm. -/
theorem bubble_diameter :
    (3.53e-3 : ℝ) ^ 3 < 6 * 1e-3 * 0.072 / (1000 * 9.81) ∧
    6 * 1e-3 * 0.072 / (1000 * 9.81) < (3.54e-3 : ℝ) ^ 3 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

end WikiPhysics.SalvatorePais
