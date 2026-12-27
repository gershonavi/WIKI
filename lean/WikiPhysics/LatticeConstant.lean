import WikiPhysics.Basic

/-!
# Lattice constant (קבוע סריג)

Checks of the derivations and worked numbers in the article.

Exact (no data):
* `gram_det`: the determinant of the Gram matrix of a cell with edges `a, b, c` and angle cosines
  `ca, cb, cg` equals `a²b²c²(1 − ca² − cb² − cg² + 2 ca cb cg)` (the triclinic volume formula, squared).
* `hex_factor`: with `cos α = cos β = 0`, `cos γ = −1/2` the bracket is `3/4` (hexagonal cell).
* `monoclinic_factor`: with `cos α = cos γ = 0` the bracket is `1 − cos²β = sin²β`.
* `fcc_contact`: `4r = a√2` gives `2r = a/√2`; `fcc_packing`: `4·(4/3)π(a√2/4)³/a³ = π/(3√2)`.

Worked numbers (`√2`, `√3` and `π` bounded with Mathlib lemmas):
* `graphite_volume`: `(√3/2)·2.461²·6.708 ∈ (35.1, 35.3)` Å³.
* `si_bond`: `5.431·√3/4 ∈ (2.351, 2.353)` Å; `cu_nn`: `3.615/√2 ∈ (2.555, 2.557)` Å.
* `fcc_packing_value`: `π/(3√2) ∈ (0.740, 0.741)`.
* `si_density_value`: `8·28.0855/(N_A (5.431020511×10⁻⁸)³) ∈ (2.3289, 2.3292)` g/cm³ (exact `N_A`).
* `bragg_si111`: `sin θ = 1.5406·√3/(2·5.431) ∈ (0.2456, 0.2457)` for Cu Kα on Si(111).
* `mismatch_gaas_si`, `mismatch_alas_gaas`: `4.08 % < f < 4.10 %` and `0.13 % < f < 0.14 %`.
* `vegard_x`, `vegard_check`: `x = 0.216/0.4053 ∈ (0.532, 0.534)`, and the alloy at `x = 0.53` has
  `a ∈ (5.867, 5.869)` Å.
* `thermal_example`: `5.431·2.6×10⁻⁶·100 ∈ (0.0014, 0.0015)` Å.

Experiment (one axiom):
* `rho_Si`: the measured density of silicon at room temperature. The bar `[2.325, 2.333]` g/cm³ is
  **ours**, a generous bar around the commonly quoted 2.329 g/cm³ (quoted from memory).
  `si_density_within_error_bar`: the density computed from the lattice constant, the molar mass
  28.0855 g/mol and `N_A` lies inside it. The lattice constant and molar mass are inputs, not
  derived.
-/

namespace WikiPhysics.LatticeConstant

noncomputable section

theorem gram_det (a b c ca cb cg : ℝ) :
    !![a ^ 2, a * b * cg, a * c * cb; a * b * cg, b ^ 2, b * c * ca; a * c * cb, b * c * ca, c ^ 2].det
      = a ^ 2 * b ^ 2 * c ^ 2 * (1 - ca ^ 2 - cb ^ 2 - cg ^ 2 + 2 * ca * cb * cg) := by
  simp [Matrix.det_fin_three]
  ring

theorem hex_factor :
    (1 : ℝ) - 0 ^ 2 - 0 ^ 2 - (-1 / 2) ^ 2 + 2 * 0 * 0 * (-1 / 2) = 3 / 4 := by norm_num

theorem monoclinic_factor (β : ℝ) :
    (1 : ℝ) - 0 ^ 2 - Real.cos β ^ 2 - 0 ^ 2 + 2 * 0 * Real.cos β * 0 = Real.sin β ^ 2 := by
  rw [Real.sin_sq]; ring

theorem fcc_contact (a : ℝ) : 2 * (a * Real.sqrt 2 / 4) = a / Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  rw [eq_div_iff hs]
  linear_combination (a / 2) * h2

theorem fcc_packing (a : ℝ) (ha : a ≠ 0) :
    4 * (4 / 3 * Real.pi * (a * Real.sqrt 2 / 4) ^ 3) / a ^ 3 = Real.pi / (3 * Real.sqrt 2) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h4 : Real.sqrt 2 ^ 4 = 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2]; norm_num
  have hs : 3 * Real.sqrt 2 ≠ 0 := by positivity
  rw [div_eq_div_iff (pow_ne_zero 3 ha) hs]
  linear_combination (Real.pi * a ^ 3 / 4) * h4

/-! ## Square-root bounds -/

theorem sqrt3_bounds : (1.732 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 1.7321 := by
  constructor
  · have h : Real.sqrt ((1.732 : ℝ) ^ 2) < Real.sqrt 3 := Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h
  · have h : Real.sqrt 3 < Real.sqrt ((1.7321 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h

theorem sqrt2_bounds : (1.4142 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.4143 := by
  constructor
  · have h : Real.sqrt ((1.4142 : ℝ) ^ 2) < Real.sqrt 2 := Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h
  · have h : Real.sqrt 2 < Real.sqrt ((1.4143 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h

/-! ## Worked numbers -/

theorem graphite_volume :
    (35.1 : ℝ) < Real.sqrt 3 / 2 * 2.461 ^ 2 * 6.708 ∧ Real.sqrt 3 / 2 * 2.461 ^ 2 * 6.708 < 35.3 := by
  obtain ⟨h1, h2⟩ := sqrt3_bounds
  constructor <;> nlinarith

theorem si_bond : (2.351 : ℝ) < 5.431 * Real.sqrt 3 / 4 ∧ 5.431 * Real.sqrt 3 / 4 < 2.353 := by
  obtain ⟨h1, h2⟩ := sqrt3_bounds
  constructor <;> nlinarith

theorem cu_nn : (2.555 : ℝ) < 3.615 / Real.sqrt 2 ∧ 3.615 / Real.sqrt 2 < 2.557 := by
  obtain ⟨h1, h2⟩ := sqrt2_bounds
  have hp : 0 < Real.sqrt 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem fcc_packing_value :
    (0.740 : ℝ) < Real.pi / (3 * Real.sqrt 2) ∧ Real.pi / (3 * Real.sqrt 2) < 0.741 := by
  obtain ⟨h1, h2⟩ := sqrt2_bounds
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : 0 < 3 * Real.sqrt 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

def rhoSiCalc : ℝ := 8 * 28.0855 / (WikiPhysics.NA * (5.431020511e-8) ^ 3)

theorem si_density_value : (2.3289 : ℝ) < rhoSiCalc ∧ rhoSiCalc < 2.3292 := by
  constructor <;> norm_num [rhoSiCalc, WikiPhysics.NA]

theorem bragg_si111 :
    (0.2456 : ℝ) < 1.5406 * Real.sqrt 3 / (2 * 5.431) ∧ 1.5406 * Real.sqrt 3 / (2 * 5.431) < 0.2457 := by
  obtain ⟨h1, h2⟩ := sqrt3_bounds
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

theorem mismatch_gaas_si :
    (0.0408 : ℝ) < (5.653 - 5.431) / 5.431 ∧ (5.653 - 5.431) / 5.431 < (0.0410 : ℝ) := by
  constructor <;> norm_num

theorem mismatch_alas_gaas :
    (0.0013 : ℝ) < (5.6605 - 5.653) / 5.653 ∧ (5.6605 - 5.653) / 5.653 < (0.0014 : ℝ) := by
  constructor <;> norm_num

theorem vegard_x :
    (0.532 : ℝ) < (5.869 - 5.653) / (6.0583 - 5.653) ∧ (5.869 - 5.653) / (6.0583 - 5.653) < (0.534 : ℝ) := by
  constructor <;> norm_num

theorem vegard_check :
    (5.867 : ℝ) < 0.53 * 6.0583 + 0.47 * 5.653 ∧ 0.53 * 6.0583 + 0.47 * 5.653 < (5.869 : ℝ) := by
  constructor <;> norm_num

theorem thermal_example :
    (0.0014 : ℝ) < 5.431 * 2.6e-6 * 100 ∧ 5.431 * 2.6e-6 * 100 < (0.0015 : ℝ) := by
  constructor <;> norm_num

/-! ## Experiment -/

/-- Measured density of silicon at room temperature, g/cm³ (unknown real number). -/
axiom rho_Si : ℝ
/-- Our generous bar around the commonly quoted 2.329 g/cm³. -/
axiom rho_Si_bar : (2.325 : ℝ) ≤ rho_Si ∧ rho_Si ≤ 2.333

theorem si_density_within_error_bar : (2.325 : ℝ) ≤ rhoSiCalc ∧ rhoSiCalc ≤ 2.333 := by
  obtain ⟨h1, h2⟩ := si_density_value
  constructor <;> linarith

end

end WikiPhysics.LatticeConstant
