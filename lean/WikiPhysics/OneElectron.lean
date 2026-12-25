import WikiPhysics.Basic

/-!
# One-electron approximation (קירוב האלקטרון הבודד)

Experimental input (axiom): the ground-state energy of helium, minus the sum of
its two ionisation energies (NIST: 24.587387 + 54.417765 eV), `−79.0052 eV`, with
**our** bar ±0.001 eV.

Theory (one-electron approximations, hartree → eV with 1 Ha = 27.211386 eV):
no repulsion `−4`, first-order `−4 + 5/8·2 = −11/4`, variational `−(27/16)²`,
Hartree–Fock `−2.86168` (numerical value, input).

Checks:
* `variational_minimum`: `E(ζ) = ζ² − 2Zζ + (5/8)ζ ≥ −(Z − 5/16)²` for all ζ,
  with equality at `ζ = Z − 5/16`; for `Z = 2`, `ζ = 27/16`, `E = −729/256`;
* `first_order`: `−4 + 5/4 = −11/4`;
* `one_electron_above_experiment`: the three variational one-electron energies
  (first order, screened, Hartree–Fock; in eV) lie above the measured value and
  outside the bar — honest: the remaining gap is the correlation energy (plus
  small relativistic and QED terms);
* `no_repulsion_below`: the no-repulsion value (not variational) lies below it;
* `correlation_energy`: `(2.903724 − 2.86168) · 27.211386` is between 1.14 and
  1.15 eV.
-/

namespace WikiPhysics.OneElectron

open WikiPhysics

def He_bar : Bar := pm (-79.0052) 0.001
axiom E_He : ℝ
axiom E_He_in : He_bar.mem E_He

theorem variational_minimum (Z ζ : ℝ) :
    -(Z - 5 / 16) ^ 2 ≤ ζ ^ 2 - 2 * Z * ζ + 5 / 8 * ζ ∧
    (Z - 5 / 16) ^ 2 - 2 * Z * (Z - 5 / 16) + 5 / 8 * (Z - 5 / 16) = -(Z - 5 / 16) ^ 2 := by
  constructor
  · nlinarith [sq_nonneg (ζ - (Z - 5 / 16))]
  · ring

theorem helium_variational : (2 - 5 / 16 : ℚ) = 27 / 16 ∧ -((27:ℚ) / 16) ^ 2 = -729 / 256 := by
  norm_num

theorem first_order : (-4 : ℚ) + 5 / 8 * 2 = -11 / 4 := by norm_num

def Ha : ℝ := 27.211386

theorem one_electron_above_experiment :
    He_bar.hi < -(11 / 4) * Ha ∧ He_bar.hi < -((27 / 16) ^ 2) * Ha ∧
    He_bar.hi < -2.86168 * Ha := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [He_bar, Ha]

/-- Dropping the (positive) repulsion is not a variational estimate: it lies below. -/
theorem no_repulsion_below : -4 * Ha < He_bar.lo := by norm_num [He_bar, Ha]

theorem correlation_energy : 1.14 < (2.903724 - 2.86168) * Ha ∧ (2.903724 - 2.86168) * Ha < 1.15 := by
  constructor <;> norm_num [Ha]

end WikiPhysics.OneElectron
