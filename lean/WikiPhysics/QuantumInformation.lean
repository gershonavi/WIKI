import WikiPhysics.Basic

/-!
# Quantum information (מידע קוונטי)

* **No experimental axiom.** The article is about the mathematical structure of quantum
  information (states, entropies, protocols, algorithms); its numbers are exact consequences
  of the formalism, not measured quantities.
* **Exact results.**
  - `no_cloning_overlap`: a cloning unitary forces the overlap of two clonable states to
    satisfy `x = x²`, hence `x = 0` or `x = 1`.
  - `teleportation_identity`: the eight amplitudes of `(α|0⟩ + β|1⟩) ⊗ |Φ⁺⟩` agree with the
    Bell-basis expansion `½ Σ |Bell⟩ ⊗ (Pauli correction)|ψ⟩` (the overall `1/√2` is a symbol
    `s`).
  - `mixture_eigenvalues`: the density matrix `[[3/4, 1/4], [1/4, 1/4]]` of the equal mixture
    of `|0⟩` and `|+⟩` has trace 1, determinant 1/8, and eigenvalues `(2 ± √2)/4`.
  - `bb84_intercept_resend`: intercept–resend in a random basis causes an error rate of 1/4.
  - `grover_N4`: for `N = 4`, `sin θ = 1/2` with `θ = π/6`, and one iteration gives
    `sin² 3θ = 1`: certain success.
  - `shor_15`: the order of 7 modulo 15 is 4 and `gcd(7² ∓ 1, 15)` gives the factors 3 and 5.
  - `repetition_code`: `3p²(1 − p) + p³ = 3p² − 2p³`, and its value for `p = 0.01`.
* **Numbers.** `(π/4)√N` for `N = 10⁶` lies between 785 and 786 (using `3.1415 < π < 3.1416`);
  the dyadic Shannon entropy 1.5 bits.
* **Not checked.** The von Neumann entropy 0.601 bit and the Holevo quantity of the mixture
  (these need logarithms), and the Holevo bound and the Tsirelson bound themselves (quoted).
-/

namespace WikiPhysics.QuantumInformation

noncomputable section

theorem no_cloning_overlap (x : ℂ) (h : x = x ^ 2) : x = 0 ∨ x = 1 := by
  have h2 : x * (x - 1) = 0 := by linear_combination -h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · left; exact h3
  · right; linear_combination h3

/-- Components c_{abc} of the three-qubit state, Bell expansion on the right. -/
theorem teleportation_identity (α β s : ℂ) :
    -- c000, c001, c010, c011, c100, c101, c110, c111
    α * s = 1 / 2 * (s * α + s * α) ∧
    (0 : ℂ) = 1 / 2 * (s * β - s * β) ∧
    (0 : ℂ) = 1 / 2 * (s * β + s * (-β)) ∧
    α * s = 1 / 2 * (s * α + s * α) ∧
    β * s = 1 / 2 * (s * β + (-s) * (-β)) ∧
    (0 : ℂ) = 1 / 2 * (s * α + (-s) * α) ∧
    (0 : ℂ) = 1 / 2 * (s * α - s * α) ∧
    β * s = 1 / 2 * (-(s * (-β)) + s * β) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem mixture_eigenvalues :
    (3 / 4 : ℝ) + 1 / 4 = 1 ∧ (3 / 4 : ℝ) * (1 / 4) - (1 / 4) * (1 / 4) = 1 / 8 ∧
      ((2 + Real.sqrt 2) / 4) ^ 2 - (2 + Real.sqrt 2) / 4 + 1 / 8 = 0 ∧
      ((2 - Real.sqrt 2) / 4) ^ 2 - (2 - Real.sqrt 2) / 4 + 1 / 8 = 0 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · linear_combination (1 / 16) * h
  · linear_combination (1 / 16) * h

/-- Larger eigenvalue between 0.853 and 0.854. -/
theorem mixture_eigen_num : 0.853 < (2 + Real.sqrt 2) / 4 ∧ (2 + Real.sqrt 2) / 4 < 0.854 := by
  have h1 : (1.412 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 2 < 1.415 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

theorem bb84_intercept_resend : (1 / 2 : ℝ) * (1 / 2) = 1 / 4 := by norm_num

theorem grover_N4 : Real.sin (Real.pi / 6) = 1 / 2 ∧ Real.sin (3 * (Real.pi / 6)) ^ 2 = 1 := by
  refine ⟨Real.sin_pi_div_six, ?_⟩
  rw [show 3 * (Real.pi / 6) = Real.pi / 2 by ring, Real.sin_pi_div_two]; norm_num

theorem grover_million : 785 < Real.pi / 4 * 1000 ∧ Real.pi / 4 * 1000 < 786 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor <;> linarith

theorem shor_15 :
    7 % 15 = 7 ∧ 7 ^ 2 % 15 = 4 ∧ 7 ^ 3 % 15 = 13 ∧ 7 ^ 4 % 15 = 1 ∧
      Nat.gcd 48 15 = 3 ∧ Nat.gcd 50 15 = 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

theorem repetition_code (p : ℝ) : 3 * p ^ 2 * (1 - p) + p ^ 3 = 3 * p ^ 2 - 2 * p ^ 3 := by ring

theorem repetition_code_num : 3 * (0.01 : ℝ) ^ 2 - 2 * (0.01 : ℝ) ^ 3 = 2.98e-4 := by norm_num

/-- H(1/2, 1/4, 1/4) with −log₂ values 1, 2, 2. -/
theorem shannon_dyadic : (1 / 2 : ℝ) * 1 + 1 / 4 * 2 + 1 / 4 * 2 = 1.5 := by norm_num

end

end WikiPhysics.QuantumInformation
