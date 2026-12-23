import WikiPhysics.Basic

/-!
# ANNNI model — ground-state competition, Lifshitz point, multiphase degeneracy, Ising limit

* Experimental axiom: order-parameter exponent of the two-dimensional Ising-like antiferromagnet
  K₂CoF₄ (neutron scattering, Ikeda and Hirakawa, 1974): β = 0.123 ± 0.008.
* within_error_bar: Onsager's exact 2D Ising value β = 1/8 lies inside the bar. Exclusions:
  mean-field β = 1/2 and 3D Ising β ≈ 0.326. This tests the J₂ = 0 limit of the ANNNI model
  (the plain Ising model) and the Ising universality of its ferromagnetic transition for
  κ < κ_L; it says nothing about the modulated phases themselves.
* Theory (algebra): ground-state energies per spin of the ferromagnet, −J₁(1 − κ), of the
  antiphase ⟨2⟩, −κJ₁, and of ⟨3⟩, −J₁(1 + κ)/3, all equal at κ = 1/2; mean-field ordering
  wave vector cos q = 1/(4κ) with Lifshitz point κ = 1/4; the number of ground states at the
  multiphase point obeys the Fibonacci recursion, growth rate φ with φ² = φ + 1.
-/

namespace WikiPhysics.ANNNI

def k2cof4 : Bar := ⟨0.123 - 0.008, 0.123 + 0.008⟩

axiom betaK2CoF4 : ℝ
axiom betaK2CoF4_measured : k2cof4.mem betaK2CoF4

theorem within_error_bar : k2cof4.mem (1/8) := by
  constructor <;> norm_num [k2cof4]

theorem mean_field_excluded : ¬ k2cof4.mem (1/2) := by
  rintro ⟨_, h⟩
  have h' : (1/2 : ℝ) ≤ 0.123 + 0.008 := h
  norm_num at h'

theorem ising3d_excluded : ¬ k2cof4.mem 0.326 := by
  rintro ⟨_, h⟩
  have h' : (0.326 : ℝ) ≤ 0.123 + 0.008 := h
  norm_num at h'

/-- Energies per spin (units of J₁) as functions of κ = −J₂/J₁. -/
def eFerro (k : ℝ) : ℝ := -(1 - k)
def eAnti2 (k : ℝ) : ℝ := -k
noncomputable def eAnti3 (k : ℝ) : ℝ := -(1 + k) / 3

theorem multiphase_point : eFerro (1/2) = eAnti2 (1/2) ∧ eAnti2 (1/2) = eAnti3 (1/2) := by
  unfold eFerro eAnti2 eAnti3; constructor <;> norm_num

theorem ferro_wins_below (k : ℝ) (h : k < 1/2) : eFerro k < eAnti2 k := by
  unfold eFerro eAnti2; linarith

theorem anti2_wins_above (k : ℝ) (h : 1/2 < k) : eAnti2 k < eFerro k := by
  unfold eFerro eAnti2; linarith

/-- ⟨3⟩ is never strictly lowest: it lies above min(ferro, ⟨2⟩) except at κ = 1/2. -/
theorem anti3_never_below (k : ℝ) : min (eFerro k) (eAnti2 k) ≤ eAnti3 k := by
  unfold eFerro eAnti2 eAnti3
  rcases le_total k (1/2) with h | h
  · exact le_trans (min_le_left _ _) (by linarith)
  · exact le_trans (min_le_right _ _) (by linarith)

/-- Mean field: J(q) = J₁cos q + J₂cos 2q is extremal where J₁ + 4J₂cos q = 0, i.e.
cos q = 1/(4κ). At κ = 1/4 this is cos q = 1 (Lifshitz point); at κ = 1/2, cos q = 1/2. -/
theorem lifshitz : (1 : ℝ) / (4 * (1/4)) = 1 ∧ (1 : ℝ) / (4 * (1/2)) = 1/2 := by norm_num

/-- Ground states at κ = 1/2 are chains of blocks of length ≥ 2: counts 1, 1, 2, 3, 5, 8 … -/
theorem block_counts : Nat.fib 1 = 1 ∧ Nat.fib 2 = 1 ∧ Nat.fib 3 = 2 ∧ Nat.fib 4 = 3 ∧
    Nat.fib 5 = 5 ∧ Nat.fib 6 = 8 := by decide

/-- Golden ratio φ = (1 + √5)/2 satisfies φ² = φ + 1 (residual entropy ln φ per spin). -/
theorem golden : ((1 + Real.sqrt 5) / 2)^2 = (1 + Real.sqrt 5) / 2 + 1 := by
  have h : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [h]

end WikiPhysics.ANNNI
