import WikiPhysics.Basic

/-!
# Helium atom

Checks for the Hebrew article "אטום ההליום" (energies in eV, `E₁ = −13.6` or `−13.6057` for hydrogen):

* without electron repulsion `E = 2Z²E₁ = −108.8` (Z = 2), which is 38 % (not 30 %) more bound than the
  measured −79.005;
* first-order perturbation `(5/8)Z·27.2 = 34`, giving −74.8;
* variational energy `(−2Z² + 27Z/4)E₁`: stationary at `Z = 27/16`, value `2(27/16)²E₁ = ½(3/2)⁶E₁`,
  and for `E₁ < 0` every other `Z` gives a higher energy; numerically −77.49;
* the effective charge `√2.9037 ≈ 1.704` that reproduces the exact energy;
* the 1s2s direct and exchange integrals `I = 17Z/81`, `J = 16Z/729` hartree give 11.42 and 1.19 eV at Z = 2;
* the quoted first and second ionisation energies (24.587387936 + 54.41776311) differ from the quoted
  total 79.005154539 by about 3.5 μeV;
* the exact non-relativistic energy −2.903724377 hartree with the reduced-mass factor
  `1/(1 + mₑ/m_α)` gives −79.0035 eV, within 0.005 eV of the measured −79.005154539 eV
  (an axiom; the window covers the relativistic and QED corrections not included).
-/

namespace WikiPhysics.HeliumAtom

open WikiPhysics

theorem no_repulsion : 2 * (2 : ℝ) ^ 2 * (-13.6) = -108.8 := by norm_num

theorem overbinding : (0.37 : ℝ) < 108.8 / 79.005154539 - 1 ∧ 108.8 / 79.005154539 - 1 < (0.38 : ℝ) := by norm_num

theorem first_order : -108.8 + 5 / 8 * 2 * (27.2 : ℝ) = -74.8 := by norm_num

/-- Variational energy, its stationary point and its value. -/
theorem var_deriv (E1 Z : ℝ) :
    HasDerivAt (fun Z => (-2 * Z ^ 2 + 27 / 4 * Z) * E1) ((-4 * Z + 27 / 4) * E1) Z := by
  have := (((hasDerivAt_pow 2 Z).const_mul (-2)).add ((hasDerivAt_id' Z).const_mul (27 / 4))).mul_const E1
  refine this.congr_deriv ?_
  push_cast
  ring

theorem var_stationary (E1 : ℝ) : (-4 * (27 / 16 : ℝ) + 27 / 4) * E1 = 0 := by ring

theorem var_value (E1 : ℝ) :
    (-2 * (27 / 16 : ℝ) ^ 2 + 27 / 4 * (27 / 16)) * E1 = 2 * (27 / 16 : ℝ) ^ 2 * E1 ∧
    2 * (27 / 16 : ℝ) ^ 2 * E1 = 1 / 2 * (3 / 2 : ℝ) ^ 6 * E1 := by
  constructor <;> ring

theorem var_minimum (E1 Z : ℝ) (hE : E1 < 0) :
    2 * (27 / 16 : ℝ) ^ 2 * E1 ≤ (-2 * Z ^ 2 + 27 / 4 * Z) * E1 := by
  have : (-2 * Z ^ 2 + 27 / 4 * Z) - 2 * (27 / 16 : ℝ) ^ 2 = -2 * (Z - 27 / 16) ^ 2 := by ring
  nlinarith [sq_nonneg (Z - 27 / 16)]

theorem var_number : (-77.50 : ℝ) < 2 * (27 / 16) ^ 2 * (-13.6057) ∧ 2 * (27 / 16) ^ 2 * (-13.6057) < (-77.48 : ℝ) := by
  norm_num

theorem effective_charge : (1.703 : ℝ) < Real.sqrt 2.9037 ∧ Real.sqrt 2.9037 < (1.705 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem exchange_integrals : (11.42 : ℝ) < 17 * 2 / 81 * 27.211386 ∧ 17 * 2 / 81 * (27.211386 : ℝ) < 11.43 ∧
    (1.19 : ℝ) < 16 * 2 / 729 * 27.211386 ∧ 16 * 2 / 729 * (27.211386 : ℝ) < 1.20 := by
  norm_num

theorem ionisation_mismatch : (3.4e-6 : ℝ) < 79.005154539 - (24.587387936 + 54.41776311) ∧
    79.005154539 - (24.587387936 + 54.41776311) < (3.6e-6 : ℝ) := by
  norm_num

/-- Measured total binding energy of helium (eV), 5 meV comparison window. -/
axiom E_meas : ℝ
axiom E_meas_bar : (pm 79.005154539 0.005).mem E_meas

theorem nonrel_within_error_bar :
    (pm 79.005154539 0.005).mem (2.903724377 * 27.211386245988 / (1 + 1 / 7294.29954171)) := by
  constructor <;> norm_num

end WikiPhysics.HeliumAtom
