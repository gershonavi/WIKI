import WikiPhysics.Basic

/-!
# Many-body problem (בעיית הגופים הרבים)

**Experimental axioms.**
* `eHe` (eV): energy to remove both electrons of helium, `79.005147`, the sum of the NIST ionisation energies
  24.587387 and 54.417760. The bar ± 0.00001 is **ours** (the table gives no error).
* `aH` (cm⁻¹): electron affinity of hydrogen, `6082.99 ± 0.15` (Lykke, Murray, Lineberger 1991; published error).

Exclusion theorems: `independent_excluded` (no repulsion), `perturbation_excluded`, `screened_excluded` (best exponential
orbitals) for helium, with the ordering demanded by the variational principle; `hminus_bound_but_screened_unbound`: the
measured affinity is positive while the screened product function lies above the energy of a separate hydrogen atom.
No approximation of the article is claimed to lie inside the error bar.

Derivations: `variational_min`, `hubbard_dimer` (exact lowest eigenvalue), `mean_field_above`.
Not checked: the repulsion integral `5/8 Z`, the Hartree–Fock number, corrections to a fixed nucleus.
-/

namespace WikiPhysics.ManyBodyProblem

open WikiPhysics

noncomputable section

axiom eHe : ℝ
axiom eHe_measured : (pm 79.005147 0.00001).mem eHe
axiom aH : ℝ
axiom aH_measured : (pm 6082.99 0.15).mem aH

/-- hartree in eV -/
def Eh : ℝ := 27.211386

/-- energy (hartree) of the product of two orbitals `e^{−ζ r}` around charge `Z` -/
def E (Z z : ℝ) : ℝ := z ^ 2 - 2 * Z * z + 5 / 8 * z

theorem variational_min (Z z : ℝ) : -(Z - 5 / 16) ^ 2 ≤ E Z z ∧ E Z (Z - 5 / 16) = -(Z - 5 / 16) ^ 2 := by
  unfold E
  constructor
  · nlinarith [sq_nonneg (z - (Z - 5 / 16))]
  · ring

theorem steps : E 2 2 = -(11 / 4) ∧ E 2 (27 / 16) = -(27 / 16) ^ 2 := by
  unfold E; constructor <;> norm_num

theorem independent_excluded : eHe < 4 * Eh := by
  have h : eHe ≤ (79.005147 : ℝ) + 0.00001 := eHe_measured.2
  unfold Eh; linarith

theorem perturbation_excluded : 11 / 4 * Eh < eHe := by
  have h : (79.005147 : ℝ) - 0.00001 ≤ eHe := eHe_measured.1
  unfold Eh; linarith

theorem screened_excluded : (27 / 16) ^ 2 * Eh < eHe ∧ eHe - (27 / 16) ^ 2 * Eh < 0.02 * eHe := by
  have h : (79.005147 : ℝ) - 0.00001 ≤ eHe := eHe_measured.1
  have h2 : eHe ≤ (79.005147 : ℝ) + 0.00001 := eHe_measured.2
  unfold Eh; constructor <;> linarith

theorem hminus_bound_but_screened_unbound : 0 < aH ∧ (∀ z, -(1 / 2 : ℝ) < E 1 z) := by
  have h : (6082.99 : ℝ) - 0.15 ≤ aH := aH_measured.1
  refine ⟨by linarith, fun z => ?_⟩
  have h1 := (variational_min 1 z).1
  norm_num at h1
  linarith

/-- affinity in eV -/
theorem affinity_eV : (0.7541 : ℝ) < 6082.99 * 1.239841984e-4 ∧ 6082.99 * 1.239841984e-4 < (0.7543 : ℝ) := by
  constructor <;> norm_num

/-- lowest root of `E (E − U) = 4 t²` -/
def Ed (U t : ℝ) : ℝ := U / 2 - Real.sqrt (U ^ 2 / 4 + 4 * t ^ 2)

theorem hubbard_dimer (U t : ℝ) : Ed U t * (Ed U t - U) = 4 * t ^ 2 := by
  have h : Real.sqrt (U ^ 2 / 4 + 4 * t ^ 2) ^ 2 = U ^ 2 / 4 + 4 * t ^ 2 := Real.sq_sqrt (by positivity)
  unfold Ed
  linear_combination h

/-- the mean-field energy is never below the exact one -/
theorem mean_field_above (U t : ℝ) (ht : 0 ≤ t) : Ed U t ≤ -2 * t + U / 2 := by
  have h : 2 * t ≤ Real.sqrt (U ^ 2 / 4 + 4 * t ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg U]
  unfold Ed; linarith

theorem dimer_numbers : -(0.83 : ℝ) < Ed 4 1 ∧ Ed 4 1 < -(0.82 : ℝ) ∧ (-2 * 1 + 4 / 2 : ℝ) = 0 := by
  have a : (2.82 : ℝ) < Real.sqrt (4 ^ 2 / 4 + 4 * 1 ^ 2) := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have b : Real.sqrt (4 ^ 2 / 4 + 4 * 1 ^ 2) < (2.83 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  unfold Ed
  refine ⟨by linarith, by linarith, by norm_num⟩

theorem spins : (2 : ℕ) ^ 10 = 1024 ∧ 10 ^ 15 < (2 : ℕ) ^ 50 ∧ 2 * 10 ^ 90 < ((2 : ℕ) ^ 100) ^ 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

end

end WikiPhysics.ManyBodyProblem
