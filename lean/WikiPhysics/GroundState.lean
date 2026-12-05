import WikiPhysics.Basic

/-!
# Ground state

Checks for the Hebrew article "מצב יסוד":

* the node-removal argument: near a node `ψ ≈ −cx`, `∫_{−ε}^{ε} (cx)² = (2/3)c²ε³`, the flattened piece
  contributes `∫_{−ε}^{ε} (cε)² = 2c²ε³`, so the new norm is `1 + (4/3)c²ε³`; the kinetic energy removed
  from the interval is `∫_{−ε}^{ε} c² = 2εc²` (order ε), while the potential terms are `2ε³c²V(0)` and
  `(2/3)ε³c²V(0)` (order ε³);
* non-degeneracy: the combination `ψ₂(x₀)ψ₁ − ψ₁(x₀)ψ₂` vanishes at `x₀`, and with
  `a² = ψ₁(x₀)² + ψ₂(x₀)²` its coefficients are normalised;
* third law: a unique ground state has `S = k_B ln 1 = 0`;
* particle in a box: `E_n = n²E₁`; an electron in a 1 nm box has `E₁ = 0.376 eV`;
* hydrogen 1s: the radial density `r² e^{−2r/a₀}` has zero derivative at `r = a₀`;
* hydrogen ionisation energy: Bohr energy with the reduced mass, times the Dirac factor `1 + α²/4`,
  minus the 1s Lamb shift (8172.9 MHz), lies inside a 1 μeV window around the measured 13.5984346 eV
  (an axiom; the window is the precision of this calculation, the measurement itself is far sharper);
* caesium: `hν` for 9 192 631 770 Hz is 3.80 × 10⁻⁵ eV and the wavelength is 3.26 cm.
-/

namespace WikiPhysics.GroundState

open WikiPhysics intervalIntegral

/-! ### Removing a node -/

theorem node_piece (c ε : ℝ) : ∫ x in (-ε)..ε, c ^ 2 * x ^ 2 = 2 / 3 * c ^ 2 * ε ^ 3 := by
  rw [intervalIntegral.integral_const_mul, integral_pow]
  ring

theorem flat_piece (c ε : ℝ) : ∫ _ in (-ε)..ε, (c * ε) ^ 2 = 2 * c ^ 2 * ε ^ 3 := by
  rw [intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

theorem new_norm (c ε : ℝ) : 1 - 2 / 3 * c ^ 2 * ε ^ 3 + 2 * c ^ 2 * ε ^ 3 = 1 + 4 / 3 * c ^ 2 * ε ^ 3 := by
  ring

/-- Kinetic energy (up to `ħ²/2m`) removed from the interval: first order in ε. -/
theorem kinetic_removed (c ε : ℝ) : ∫ _ in (-ε)..ε, c ^ 2 = 2 * ε * c ^ 2 := by
  rw [intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

/-- Potential terms with `V ≈ V(0)` on the interval: third order in ε. -/
theorem potential_flat (c ε V0 : ℝ) : ε ^ 2 * c ^ 2 * ∫ _ in (-ε)..ε, V0 = 2 * ε ^ 3 * c ^ 2 * V0 := by
  rw [intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

theorem potential_node (c ε V0 : ℝ) : c ^ 2 * ∫ x in (-ε)..ε, x ^ 2 * V0 = 2 / 3 * ε ^ 3 * c ^ 2 * V0 := by
  rw [intervalIntegral.integral_mul_const, integral_pow]
  ring

/-! ### Non-degeneracy -/

theorem combination_vanishes (p q A : ℂ) : (q * p - p * q) / A = 0 := by
  ring

theorem coefficients_normalised (p q a : ℝ) (ha : 0 < a) (h : a ^ 2 = p ^ 2 + q ^ 2) :
    (q / a) ^ 2 + (-p / a) ^ 2 = 1 := by
  have : a ≠ 0 := ha.ne'
  field_simp
  linarith

/-! ### Third law -/

theorem unique_ground_state_entropy : kB * Real.log 1 = 0 := by simp

/-! ### Particle in a box -/

/-- Electron mass, CODATA 2022 (kg). -/
def me : ℝ := 9.1093837139e-31

theorem box_ratio (n E1 : ℝ) : n ^ 2 * E1 / E1 = n ^ 2 ∨ E1 = 0 := by
  by_cases h : E1 = 0
  · right; exact h
  · left; field_simp

theorem box_1nm : (0.375 : ℝ) < h ^ 2 / (8 * me * 1e-18) / e ∧ h ^ 2 / (8 * me * 1e-18) / e < (0.377 : ℝ) := by
  unfold h me e; norm_num

/-! ### Hydrogen 1s -/

theorem radial_deriv (a r : ℝ) (ha : a ≠ 0) :
    HasDerivAt (fun r => r ^ 2 * Real.exp (-2 * r / a))
      (2 * r * Real.exp (-2 * r / a) * (1 - r / a)) r := by
  have h1 := hasDerivAt_pow 2 r
  have h2 := (((hasDerivAt_id' r).const_mul (-2)).div_const a).exp
  refine (h1.mul h2).congr_deriv ?_
  push_cast
  field_simp
  ring

theorem radial_peak (a : ℝ) (ha : a ≠ 0) : 2 * a * Real.exp (-2 * a / a) * (1 - a / a) = 0 := by
  rw [div_self ha]; ring

/-- Bohr energy with reduced mass, Dirac factor, minus the 1s Lamb shift (eV). -/
noncomputable def ionisation_theory : ℝ :=
  13.605693122990 * (1 / (1 + 1 / 1836.15267343)) * (1 + (1 / 137.035999177) ^ 2 / 4) - 8172.9e6 * h / e

/-- Measured ionisation energy of hydrogen (eV), with a 1 μeV comparison window. -/
axiom ionisation_meas : ℝ
axiom ionisation_meas_bar : (pm 13.5984346 0.000001).mem ionisation_meas

theorem ionisation_within_error_bar : (pm 13.5984346 0.000001).mem ionisation_theory := by
  unfold ionisation_theory h e
  constructor <;> norm_num

/-- Without the Dirac and Lamb terms the Bohr value misses by more than 1 × 10⁻⁴ eV. -/
theorem bohr_alone_outside : 13.605693122990 * (1 / (1 + 1 / 1836.15267343)) < (13.5984346 - 0.0001 : ℝ) := by
  norm_num

/-! ### Caesium -/

theorem caesium_energy : (3.80e-5 : ℝ) < h * 9192631770 / e ∧ h * 9192631770 / e < (3.81e-5 : ℝ) := by
  unfold h e; norm_num

theorem caesium_wavelength : (0.0326 : ℝ) < c / 9192631770 ∧ c / 9192631770 < (0.0327 : ℝ) := by
  unfold c; norm_num

end WikiPhysics.GroundState
