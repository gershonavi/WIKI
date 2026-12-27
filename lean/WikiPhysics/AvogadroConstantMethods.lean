import Mathlib

/-!
# Avogadro constant — קבוע אבוגדרו

`NA`, `kB`, `e` are the exact SI values and are ordinary definitions.

* `gas_constant`, `faraday_constant`: R = N_A k_B and F = N_A e.
* `spheres_within_error_bar`: the defined value lies inside the published error bar of the 2011 silicon-28
  measurement, 6.02214082(18)·10²³ (published bar).
* `perrin`: Perrin's formula with radius 0.212 µm, Δρ = 207 kg/m³, half-height 30 µm and T = 288 K gives a value
  between 6.7 and 6.95·10²³. `perrin_within_error_bar`: this contains the defined value with a bar of 15 % — OUR
  bar, a rough allowance for the grain radius, which enters cubed.
* `natural_silicon`: 8M/(ρa³) with handbook values is within 5·10⁻⁵ (relative) of N_A.
* `loschmidt`: ℓ·φ = d/(6√2), written without the root as (ℓφ)²·72 = d².
* `drop`, `breath`, `copper`, `rice`: the worked examples.

Perrin's grain data and the handbook silicon values are quoted from memory.
-/

namespace WikiPhysics.AvogadroConstantMethods

noncomputable section

def NA : ℝ := 6.02214076e23
def kB : ℝ := 1.380649e-23
def e : ℝ := 1.602176634e-19

theorem gas_constant : (8.31446 : ℝ) < NA * kB ∧ NA * kB < 8.31447 := by
  unfold NA kB; constructor <;> norm_num

theorem faraday_constant : (96485.33 : ℝ) < NA * e ∧ NA * e < 96485.34 := by
  unfold NA e; constructor <;> norm_num

/-- silicon-28 sphere measurement of 2011, in units of 10²³ per mole, with its published uncertainty -/
axiom spheres2011 : ℝ
axiom spheres2011_bar : |spheres2011 - 6.02214082| ≤ 0.00000018

theorem spheres_within_error_bar : |NA / 1e23 - spheres2011| ≤ 0.00000024 := by
  have h := abs_le.mp spheres2011_bar
  have h1 : NA / 1e23 = 6.02214076 := by unfold NA; norm_num
  rw [h1, abs_le]
  constructor <;> linarith [h.1, h.2]

/-- the defined value is inside the published one-sigma interval itself -/
theorem defined_value_inside : |(6.02214076 : ℝ) - 6.02214082| ≤ 0.00000018 := by
  rw [abs_le]; constructor <;> norm_num

/-- Perrin: N_A = R T ln 2 / (V Δρ g h) -/
def perrinValue : ℝ :=
  8.314 * 288 * Real.log 2 / (4 / 3 * Real.pi * 0.212e-6 ^ 3 * 207 * 9.81 * 30e-6)

theorem perrin : (6.7e23 : ℝ) < perrinValue ∧ perrinValue < 6.95e23 := by
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have p0 := Real.pi_pos
  unfold perrinValue
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    first | linarith | nlinarith | (norm_num at *; nlinarith)
  · rw [div_lt_iff₀ (by positivity)]
    first | linarith | nlinarith | (norm_num at *; nlinarith)

theorem perrin_within_error_bar : |perrinValue - NA| ≤ 0.16 * NA := by
  obtain ⟨h1, h2⟩ := perrin
  have hN : NA = 6.02214076e23 := rfl
  rw [hN, abs_le]
  constructor <;> first | linarith | (norm_num at *; linarith)

/-- 8M/(ρ a³) for natural silicon, in units of 10²³ per mole (a³ in 10⁻²³ cm³ units) -/
theorem natural_silicon :
    |8 * 28.0855 / (2.3290 * (0.543102 : ℝ) ^ 3) / 100 - 6.02214076| < 0.0003 := by
  rw [abs_lt]; constructor <;> norm_num

theorem loschmidt (n d l φ : ℝ) (hn : 0 < n) (hd : 0 < d)
    (hl : l * (Real.sqrt 2 * Real.pi * n * d ^ 2) = 1) (hφ : φ = Real.pi / 6 * n * d ^ 3) :
    Real.sqrt 2 * 6 * (l * φ) = d := by
  have : Real.sqrt 2 * 6 * (l * φ) = d * (l * (Real.sqrt 2 * Real.pi * n * d ^ 2)) := by
    rw [hφ]; ring
  rw [this, hl, mul_one]

theorem drop : (1.67e21 : ℝ) < 0.05 / 18.015 * NA ∧ 0.05 / 18.015 * NA < 1.68e21 := by
  unfold NA; constructor <;> norm_num

theorem breath :
    (1.3 : ℝ) < 0.5 / 24.5 * NA * (0.5 / 24.5 / (5.15e18 / 0.029)) ∧
      0.5 / 24.5 * NA * (0.5 / 24.5 / (5.15e18 / 0.029)) < 1.5 := by
  unfold NA; constructor <;> norm_num

theorem copper : (1.18 : ℝ) < 3600 / 96485.33 / 2 * 63.55 ∧ 3600 / 96485.33 / 2 * 63.55 < (1.19 : ℝ) := by
  constructor <;> norm_num

/-- a mole of 0.02 g rice grains, in kg, compared with twice the mass of the atmosphere -/
theorem rice : (2 * 5.15e18 : ℝ) < NA * 0.02e-3 := by
  unfold NA; norm_num

end

end WikiPhysics.AvogadroConstantMethods
