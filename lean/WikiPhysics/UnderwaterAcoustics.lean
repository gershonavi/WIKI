import WikiPhysics.Basic

/-!
# Underwater acoustics (אקוסטיקה תת-ימית)

**Experimental axiom** (m/s): speed of sound in Lake Geneva at 8 °C, Colladon and Sturm, 1826: `1435`. No error was found in
our source; the bar `± 1 %` (14.35) is **ours**.
* `modern_within_error_bar`: the NPL polynomial (Leroy et al. 2008) for fresh water at 8 °C gives 1439.1, inside;
* `air_excluded`: the speed in air, 343 m/s, is outside.

Checked: `profile` (Mackenzie's equation at three depths, with a minimum in the middle), `bulk_speed`, `reflection` and
`energy_transmitted` at the surface, `intensity_factor` (`20² · 3600 = 1.44 · 10⁶`), `snell_invariant` (a ray that satisfies
Snell's law with `c = c₀ + g z` has curvature `g/c · cos θ`), `echo`, `doppler`, `thermometer`.

Not checked: logarithms (61.6 dB), absorption values, the ray figure.
* `sound_from_momentum`: p = K v/c and p = ρ c v give c² = K/ρ; `sonar_equation` (20 log₁₀ values are inputs); `bubbly_water`; `cone` (squares).
-/

namespace WikiPhysics.UnderwaterAcoustics

open WikiPhysics

noncomputable section

axiom cGeneva : ℝ
axiom cGeneva_measured : (pm 1435 14.35).mem cGeneva

/-- fresh water at the surface, temperature in °C -/
def cFresh (T : ℝ) : ℝ := 1402.5 + 5 * T - 5.44e-2 * T ^ 2 + 2.1e-4 * T ^ 3

theorem modern_within_error_bar : (pm 1435 14.35).mem (cFresh 8) := by
  constructor
  · show (1435 : ℝ) - 14.35 ≤ cFresh 8
    unfold cFresh; norm_num
  · show cFresh 8 ≤ (1435 : ℝ) + 14.35
    unfold cFresh; norm_num

theorem air_excluded : (343 : ℝ) < cGeneva := by
  have h : (1435 : ℝ) - 14.35 ≤ cGeneva := cGeneva_measured.1
  linarith

/-- Mackenzie's equation at salinity 35 -/
def cSea (T D : ℝ) : ℝ := 1448.96 + 4.591 * T - 5.304e-2 * T ^ 2 + 2.374e-4 * T ^ 3 + 1.630e-2 * D + 1.675e-7 * D ^ 2
  - 7.139e-13 * T * D ^ 3

theorem profile : (1521 : ℝ) < cSea 20 0 ∧ cSea 20 0 < (1522 : ℝ) ∧ (1482.9 : ℝ) < cSea 4 1000 ∧ cSea 4 1000 < (1483 : ℝ) ∧
    (1525 : ℝ) < cSea 2 4000 ∧ cSea 2 4000 < (1526 : ℝ) := by
  unfold cSea; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

theorem bulk_speed : (1480 : ℝ) < Real.sqrt (2.2e9 / 1000) ∧ Real.sqrt (2.2e9 / 1000) < (1484 : ℝ) := by
  constructor
  · exact (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num)

/-- reflection coefficient from medium 1 to medium 2 -/
def refl (Z1 Z2 : ℝ) : ℝ := (Z2 - Z1) / (Z2 + Z1)

theorem reflection : -(0.9995 : ℝ) < refl 1.5e6 415 ∧ refl 1.5e6 415 < -(0.9994 : ℝ) := by
  unfold refl; constructor <;> norm_num

theorem energy_transmitted (Z1 Z2 : ℝ) (h : Z2 + Z1 ≠ 0) :
    1 - refl Z1 Z2 ^ 2 = 4 * Z1 * Z2 / (Z2 + Z1) ^ 2 := by
  unfold refl
  field_simp
  try ring

theorem energy_number : (0.0011 : ℝ) < 4 * 1.5e6 * 415 / (415 + 1.5e6) ^ 2 ∧
    4 * 1.5e6 * 415 / (415 + 1.5e6) ^ 2 < (0.00111 : ℝ) := by constructor <;> norm_num

/-- the same pressure level number means `20²` more squared pressure in air and 3600 times less impedance -/
theorem intensity_factor : (20 : ℝ) ^ 2 * 3600 = 1.44e6 := by norm_num

/-- along a ray `z' = sin θ` and Snell `cos θ = a (c₀ + g z)`: differentiating gives `θ' = −a g` where `sin θ ≠ 0`.
`dcos = −sin θ θ'` is the derivative of the left side, `a g sin θ` that of the right side -/
theorem snell_invariant (a g s dth : ℝ) (hs : s ≠ 0) (h : -s * dth = a * (g * s)) : dth = -(a * g) := by
  have h2 : s * (dth + a * g) = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd h3 hs
  · linarith

theorem radius : (1500 : ℝ) / 0.016 = 93750 := by norm_num
theorem echo : (1500 : ℝ) * 4 / 2 = 3000 := by norm_num
theorem doppler : (0.68 : ℝ) < 2 * 0.5144 / 1500 * 1000 ∧ 2 * 0.5144 / 1500 * 1000 < (0.69 : ℝ) := by constructor <;> norm_num
theorem thermometer : (8.8 : ℝ) < 5e6 / 1500 * (4 / 1500) ∧ 5e6 / 1500 * (4 / 1500) < (8.9 : ℝ) := by constructor <;> norm_num

theorem sound_from_momentum (p K v c rho : ℝ) (hv : v ≠ 0) (hc : c ≠ 0) (hr : rho ≠ 0) (h1 : p = K * v / c) (h2 : p = rho * c * v) :
    c ^ 2 = K / rho := by
  rw [h1, div_eq_iff hc] at h2
  rw [eq_div_iff hr]
  have h3 : v * (c ^ 2 * rho) = v * K := by linear_combination -h2
  exact mul_left_cancel₀ hv h3
theorem sonar_equation : (220 - 2 * (60 + 1) + 10 - 60 : ℝ) = 48 ∧ (220 - 2 * (74 + 5) + 10 - 60 : ℝ) = 12 ∧
    (220 - 2 * (80 + 10) + 10 - 60 : ℝ) = -10 := by norm_num
theorem bubbly_water : (374 : ℝ) ^ 2 < 1.4 * 1e5 / 1e-3 / 1000 ∧ (1.4 * 1e5 / 1e-3 / 1000 : ℝ) < 375 ^ 2 := by constructor <;> norm_num
theorem cone : |(343 / 1480 : ℝ) - 0.2318| < 0.0001 := by rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.UnderwaterAcoustics
