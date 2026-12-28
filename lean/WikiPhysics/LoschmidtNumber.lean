import WikiPhysics.Basic

/-!
# Loschmidt constant (מספר לושמידט)

Exact statements:
* `n0_val`: `p₀ / (k_B T₀)` from the exact SI value of `k_B`; `molar`: the same number is `N_A / V_m`;
* `size`: Loschmidt's elimination, `ε l = s / 8`, and `size_maxwell` with Maxwell's mean free path;
* the worked numbers.

Experiment (axiom):
* `n_meas`: the CODATA 2014 value 2.6867811(15) × 10²⁵ m⁻³, a measured quantity before the 2019 redefinition.
  This value is quoted **from memory**; its published standard uncertainty is used as the bar.
* `n0_within_error_bar`: the exact value of today lies inside it.
* `loschmidt_1865`: the density that follows from Loschmidt's own numbers is more than ten times too small.
* `wall_flux`: n₀ v̄/4 with v̄ = 447 m/s. `wavelength_cube`: number of molecules in a cube of 500 nm and the relative fluctuation, by squares. `viscosity_path`, `virial_shift`: worked numbers (viscosity, density and virial coefficients from memory). The 2014 CODATA value could not be found in the pages consulted.
-/

namespace WikiPhysics.LoschmidtNumber

noncomputable section

open Real

def n (p T : ℝ) : ℝ := p / (kB * T)

def n0 : ℝ := n 101325 273.15

theorem n0_val : (2.6867801e25 : ℝ) < n0 ∧ n0 < (2.6867802e25 : ℝ) := by
  unfold n0 n kB; constructor <;> norm_num

theorem molar : n0 = NA / (R * 273.15 / 101325) := by
  unfold n0 n R kB NA; norm_num

/-- units of 10²⁵ m⁻³ -/
axiom n_meas : ℝ
axiom n_meas_bar : (pm 2.6867811 0.0000015).mem n_meas

theorem n0_within_error_bar : (pm 2.6867811 0.0000015).mem (n0 / 1e25) := by
  constructor
  · show (2.6867811 : ℝ) - 0.0000015 ≤ n0 / 1e25
    unfold n0 n kB; norm_num
  · show n0 / 1e25 ≤ (2.6867811 : ℝ) + 0.0000015
    unfold n0 n kB; norm_num

theorem other_conditions : (2.651e25 : ℝ) < n 100000 273.15 ∧ n 100000 273.15 < (2.652e25 : ℝ) ∧
    (2.503e25 : ℝ) < n 101325 293.15 ∧ n 101325 293.15 < (2.504e25 : ℝ) ∧
    (2.461e25 : ℝ) < n 101325 298.15 ∧ n 101325 298.15 < (2.462e25 : ℝ) := by
  unfold n kB; norm_num

/-! ## Loschmidt's argument -/

theorem size (p n s : ℝ) (hp : p ≠ 0) (hn : n ≠ 0) (hs : s ≠ 0) :
    (n * (p * s ^ 3 / 6)) * (3 / (4 * p * n * s ^ 2)) = s / 8 := by
  field_simp
  try ring

/-- `r = √2`: with `l = 1/(√2 π n s²)` one gets `6 √2 ε l = s` -/
theorem size_maxwell (p n s r : ℝ) (hp : p ≠ 0) (hn : n ≠ 0) (hs : s ≠ 0) (hr : r ≠ 0) :
    6 * r * ((n * (p * s ^ 3 / 6)) * (1 / (r * p * n * s ^ 2))) = s := by
  field_simp

theorem his_diameter : (0.969 : ℝ) < 8 * 8.66e-4 * 140 ∧ (8 * 8.66e-4 * 140 : ℝ) < (0.971 : ℝ) := by norm_num

theorem loschmidt_1865 : 10 * (6 * 8.66e-4 / (π * (0.97e-9) ^ 3)) < n0 := by
  have h1 := pi_gt_d4
  have h2 := n0_val.1
  have h3 : 6 * 8.66e-4 / (π * (0.97e-9) ^ 3) < 6 * 8.66e-4 / (3.1415 * (0.97e-9 : ℝ) ^ 3) := by
    apply div_lt_div_of_pos_left
    · norm_num
    · norm_num
    · have : (0 : ℝ) < (0.97e-9 : ℝ) ^ 3 := by norm_num
      exact mul_lt_mul_of_pos_right h1 this
  have h4 : 6 * 8.66e-4 / (3.1415 * (0.97e-9 : ℝ) ^ 3) < 1.82e24 := by norm_num
  linarith

/-! ## Other worked numbers -/

/-- volume per molecule: a cube of side 3.34 nm -/
theorem side : (3.33e-9 : ℝ) ^ 3 * n0 < 1 ∧ 1 < (3.35e-9 : ℝ) ^ 3 * n0 := by
  obtain ⟨a, b⟩ := n0_val
  constructor <;> nlinarith

theorem last_breath : (1.6 : ℝ) < (0.5e-3 * 2.687e25) ^ 2 / (5.1e18 / 0.029 * 6.022e23) ∧
    (0.5e-3 * 2.687e25) ^ 2 / (5.1e18 / 0.029 * 6.022e23) < (1.8 : ℝ) := by norm_num

theorem charge : (1.60e-19 : ℝ) < 96485 / (2 * (0.011207 * 2.6868e25)) ∧
    96485 / (2 * (0.011207 * 2.6868e25)) < (1.61e-19 : ℝ) := by norm_num

theorem oxygen : (5.31e-26 : ℝ) < 1.429e-3 / 2.687e22 ∧ (1.429e-3 / 2.687e22 : ℝ) < (5.33e-26 : ℝ) := by norm_num

theorem wall_flux : |(2.68678e25 * 447 / 4 / 1e27 : ℝ) - 3.0| < 0.01 := by rw [abs_lt]; constructor <;> norm_num

theorem wavelength_cube : |(2.68678e25 * (5e-7) ^ 3 / 1e6 : ℝ) - 3.36| < 0.01 ∧ (1830 : ℝ) ^ 2 < 2.68678e25 * (5e-7) ^ 3 ∧ 2.68678e25 * (5e-7) ^ 3 < (1835 : ℝ) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_lt]; constructor <;> norm_num
  · norm_num
  · norm_num

theorem viscosity_path : |(3 * 1.72e-5 / (1.293 * 447) * 1e9 : ℝ) - 89| < 0.5 := by rw [abs_lt]; constructor <;> norm_num

theorem virial_shift : |(150 / 22414 : ℝ) - 0.0067| < 0.0001 ∧ |(12 / 22414 : ℝ) - 0.0005| < 0.0001 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

end

end WikiPhysics.LoschmidtNumber
