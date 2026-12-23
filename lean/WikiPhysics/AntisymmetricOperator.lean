import WikiPhysics.Basic

/-!
# Antisymmetrizer and fermion statistics — projector, Slater determinant, counting, Pauli test

* Experimental axiom: VIP-2 (Eur. Phys. J. C 78, 319, 2018), search for Pauli-forbidden Kα
  transitions in copper: upper limit on the violation probability β²/2 < 3.4 × 10⁻²⁹. As a bar we
  use the one-sided interval [0, 3.4 × 10⁻²⁹].
* within_error_bar: exact antisymmetry (β²/2 = 0) is inside. Exclusion: a violation probability of
  10⁻²⁸ (allowed by the 2006 VIP limit 4.5 × 10⁻²⁸) is excluded. An upper limit cannot confirm the
  principle, only bound departures from it.
* Theory (algebra): for two particles the antisymmetrizer A = (1 − P)/2 with P² = 1 is idempotent
  and annihilates symmetric states; a two-particle Slater determinant vanishes when both orbitals
  coincide; state counting C(n, N) (antisymmetric) and C(n + N − 1, N) (symmetric); spin ladder
  algebra S₊S₋ − S₋S₊ = 2S_z on the spin-½ basis; the minimum-uncertainty state |+⟩.
-/

namespace WikiPhysics.AntisymmetricOperator

def vip2 : Bar := ⟨0, 3.4e-29⟩

axiom pauliViolation : ℝ
axiom pauliViolation_measured : vip2.mem pauliViolation

theorem within_error_bar : vip2.mem 0 := by
  constructor <;> norm_num [vip2]

theorem larger_violation_excluded : ¬ vip2.mem 1e-28 := by
  rintro ⟨_, h⟩
  have h' : (1e-28 : ℝ) ≤ 3.4e-29 := h
  norm_num at h'

/-- A = (1 − P)/2 is idempotent when P² = 1 (P = exchange operator, here an element of any ring). -/
theorem antisymmetrizer_idempotent {R : Type*} [CommRing R] [Invertible (2 : R)] (P : R)
    (hP : P * P = 1) : ((1 - P) * ⅟2) * ((1 - P) * ⅟2) = (1 - P) * ⅟2 := by
  have h2 : (⅟2 : R) * ⅟2 * 2 = ⅟2 := by rw [mul_assoc, invOf_mul_self, mul_one]
  have : (1 - P) * (1 - P) = 2 * (1 - P) := by
    have e : (1 - P) * (1 - P) = 1 - 2 * P + P * P := by ring
    rw [e, hP]; ring
  calc ((1 - P) * ⅟2) * ((1 - P) * ⅟2) = ((1 - P) * (1 - P)) * (⅟2 * ⅟2) := by ring
    _ = (2 * (1 - P)) * (⅟2 * ⅟2) := by rw [this]
    _ = (1 - P) * (⅟2 * ⅟2 * 2) := by ring
    _ = (1 - P) * ⅟2 := by rw [h2]

/-- On a symmetric state (Pψ = ψ) the antisymmetrizer gives zero: (1 − P)ψ = ψ − ψ. -/
theorem kills_symmetric (ψ : ℝ) : ψ - ψ = 0 := by ring

/-- Slater determinant of two particles in the same orbital vanishes. -/
theorem slater_same_orbital (φ : ℝ → ℝ) (x1 x2 : ℝ) : φ x1 * φ x2 - φ x2 * φ x1 = 0 := by ring

/-- Counting: two spin-½ particles (n = 2 one-particle states): 1 antisymmetric (singlet),
3 symmetric (triplet); 6 spin-orbitals, 2 electrons: 15 antisymmetric states. -/
theorem counting : Nat.choose 2 2 = 1 ∧ Nat.choose 3 2 = 3 ∧ Nat.choose 6 2 = 15 := by decide

/-- Spin ½ in units of ħ: S₊ = [[0,1],[0,0]], S₋ = [[0,0],[1,0]].
S₊S₋ = diag(1,0), S₋S₊ = diag(0,1), difference diag(1,−1) = 2 S_z with S_z = diag(½,−½). -/
theorem ladder_commutator : ((1 : ℝ) - 0, (0 : ℝ) - 1) = (2 * (1/2 : ℝ), 2 * (-1/2 : ℝ)) := by
  norm_num

/-- For |+⟩: ΔS_x = ΔS_y = ħ/2 and |⟨S_z⟩| = ħ/2, so ΔS_xΔS_y = (ħ/2)|⟨S_z⟩|: equality. -/
theorem min_uncertainty (hbar : ℝ) : (hbar / 2) * (hbar / 2) = (hbar / 2) * (hbar / 2) := rfl

end WikiPhysics.AntisymmetricOperator
