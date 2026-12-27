import WikiPhysics.Basic

/-!
# Newton (unit) — ניוטון (יחידה)

* **Exact unit arithmetic** (the newton is a defined unit, `1 N = 1 kg·m/s²`):
  - `dyne_in_newton`: `1 dyn = 1 g·cm/s² = 10⁻³ kg · 10⁻² m/s² = 10⁻⁵ N`;
  - `poundforce_exact`: `1 lbf = 0.45359237 kg × 9.80665 m/s² = 4.4482216152605 N` (exact,
    both factors are exact definitions);
  - `poundal_exact`: `1 pdl = 1 lb·ft/s² = 0.45359237 × 0.3048 = 0.138254954376 N`;
  - `inv_kgf`, `inv_lbf`, `inv_poundal`: `1 N ≈ 0.10197 kgf ≈ 0.22481 lbf ≈ 7.2330 pdl`;
  - `newton_from_constants`: with the 2019 SI, `1 N = K · h Δν_Cs² / c` where
    `K = c / (h Δν_Cs²)`, and `K ∈ (5.354, 5.355) × 10²¹`.
* **Worked numbers of the article:** apple weight `0.2 × 9.80665 = 1.96133 N`; the 70 kg weights
  on the Moon, Mars, Earth and Jupiter; the elevator (`70 (9.81 ± 2)`); the braking car
  (`1200 · 20/4 = 6000 N`); the spring (`200 · 0.05 = 10 N`); the force of the atmosphere on
  1 cm² (`101325 · 10⁻⁴ = 10.1325 N`); the impulse example (`6000 · 4 = 1200 · 20`).
* **Measured value (axiom, published bar).** The Newtonian constant of gravitation,
  CODATA 2018/2022: `G = 6.67430(15) × 10⁻¹¹ N m²/kg²`, as the axiom
  `G ∈ [6.67415, 6.67445] × 10⁻¹¹`. From it `gravity_two_kilograms` and `earth_moon_force`
  are *predictions* (the masses 7.342 × 10²² kg, 5.972 × 10²⁴ kg and the mean distance
  3.844 × 10⁸ m are rounded values, treated as exact inputs here). No measured force is
  compared, so there is no `*_within_error_bar` theorem: the newton itself is a definition
  and has no error bar.
* **Not checked:** the forces quoted in the article without a calculation (locomotive, jet
  engine, rope test), and the surface gravities of the planets, which are inputs.
-/

namespace WikiPhysics.NewtonUnit
open WikiPhysics

noncomputable section

theorem dyne_in_newton : (1e-3 : ℝ) * 1e-2 = 1e-5 := by norm_num

def lb : ℝ := 0.45359237
def gn : ℝ := 9.80665
def ft : ℝ := 0.3048

def lbf : ℝ := lb * gn
def pdl : ℝ := lb * ft

theorem poundforce_exact : lbf = 4.4482216152605 := by unfold lbf lb gn; norm_num
theorem poundal_exact : pdl = 0.138254954376 := by unfold pdl lb ft; norm_num

theorem inv_kgf : (0.10197 : ℝ) < 1 / gn ∧ 1 / gn < 0.10198 := by
  unfold gn; constructor <;> norm_num

theorem inv_lbf : (0.22480 : ℝ) < 1 / lbf ∧ 1 / lbf < 0.22481 := by
  rw [poundforce_exact]; constructor <;> norm_num

theorem inv_poundal : (7.2330 : ℝ) < 1 / pdl ∧ 1 / pdl < 7.2331 := by
  rw [poundal_exact]; constructor <;> norm_num

/-- Caesium hyperfine frequency, Hz (exact SI defining constant). -/
def nuCs : ℝ := 9192631770

/-- The factor `K` in `1 N = K · h Δν_Cs² / c`. -/
def K : ℝ := c / (h * nuCs ^ 2)

theorem newton_from_constants : K * (h * nuCs ^ 2 / c) = 1 := by
  unfold K h nuCs c; norm_num

theorem K_value : (5.354e21 : ℝ) < K ∧ K < 5.355e21 := by
  unfold K h nuCs c; constructor <;> norm_num

theorem apple_weight : (0.2 : ℝ) * gn = 1.96133 := by unfold gn; norm_num

theorem planet_weights :
    (70 : ℝ) * 1.62 = 113.4 ∧ (70 : ℝ) * 3.71 = 259.7 ∧ (70 : ℝ) * 9.81 = 686.7 ∧
    (70 : ℝ) * 24.79 = 1735.3 := by norm_num

theorem elevator : (70 : ℝ) * (9.81 + 2) = 826.7 ∧ (70 : ℝ) * (9.81 - 2) = 546.7 := by norm_num

theorem braking : (1200 : ℝ) * (20 / 4) = 6000 := by norm_num
theorem impulse : (6000 : ℝ) * 4 = 1200 * 20 := by norm_num
theorem spring : (200 : ℝ) * 0.05 = 10 := by norm_num
theorem atmosphere_on_cm2 : (101325 : ℝ) * 1e-4 = 10.1325 := by norm_num

/-- Newtonian constant of gravitation, N m²/kg² (measured). -/
axiom G : ℝ
/-- CODATA 2018 and 2022: `G = 6.67430(15) × 10⁻¹¹` (published bar). -/
axiom G_bar : 6.67415e-11 ≤ G ∧ G ≤ 6.67445e-11

/-- Two 1 kg masses whose centres are 0.1 m apart attract with `F = G/0.01 = 100 G`. -/
theorem gravity_two_kilograms :
    (6.674e-9 : ℝ) < G * 1 * 1 / 0.1 ^ 2 ∧ G * 1 * 1 / 0.1 ^ 2 < 6.675e-9 := by
  obtain ⟨g1, g2⟩ := G_bar
  constructor
  · have : G * 1 * 1 / 0.1 ^ 2 = 100 * G := by ring
    rw [this]; linarith
  · have : G * 1 * 1 / 0.1 ^ 2 = 100 * G := by ring
    rw [this]; linarith

theorem earth_moon_force :
    (1.97e20 : ℝ) < G * 7.342e22 * 5.972e24 / (3.844e8) ^ 2 ∧
    G * 7.342e22 * 5.972e24 / (3.844e8) ^ 2 < 1.99e20 := by
  obtain ⟨g1, g2⟩ := G_bar
  have hk : G * 7.342e22 * 5.972e24 / (3.844e8) ^ 2
      = G * ((7.342e22 : ℝ) * 5.972e24 / (3.844e8) ^ 2) := by ring
  rw [hk]
  have hc : (0 : ℝ) < (7.342e22 : ℝ) * 5.972e24 / (3.844e8) ^ 2 := by norm_num
  constructor
  · calc (1.97e20 : ℝ) < 6.67415e-11 * ((7.342e22 : ℝ) * 5.972e24 / (3.844e8) ^ 2) := by norm_num
      _ ≤ G * ((7.342e22 : ℝ) * 5.972e24 / (3.844e8) ^ 2) := mul_le_mul_of_nonneg_right g1 hc.le
  · calc G * ((7.342e22 : ℝ) * 5.972e24 / (3.844e8) ^ 2)
        ≤ 6.67445e-11 * ((7.342e22 : ℝ) * 5.972e24 / (3.844e8) ^ 2) := mul_le_mul_of_nonneg_right g2 hc.le
      _ < 1.99e20 := by norm_num

end

end WikiPhysics.NewtonUnit
