import WikiPhysics.Basic

/-!
# Quantum information science (מדע המידע הקוונטי)

* **Teleportation identity.** For real amplitudes a, b and s = 1/√2 (any s works algebraically), the eight
  components of |ψ⟩⊗|Φ⁺⟩ equal ½ Σ (Bell state) ⊗ (Pauli-corrected |ψ⟩).
* **BB84 intercept–resend.** Eve chooses the wrong basis with probability ½, and then Bob's sifted bit is wrong
  with probability ½: error rate ¼.
* **Three-qubit repetition code.** p_L = 3p² − 2p³ < p for 0 < p < ½; at p = 0.01, p_L = 2.98·10⁻⁴.
* **Shor for 15 with a = 7.** 7⁴ ≡ 1, 7² ≢ 1 (mod 15); gcd(7² − 1, 15) = 3, gcd(7² + 1, 15) = 5.
* **Grover.** N = 4: one iteration gives sin²(3·π/6) = 1. N = 10⁶: (π/4)√N between 785 and 786 iterations.
-/

namespace WikiPhysics.QuantumInformationScience

/-- Components indexed by (q₁q₂q₃). Left: (a|0⟩+b|1⟩)⊗s(|00⟩+|11⟩).
Right: ½[Φ⁺(a,b) + Φ⁻(a,−b) + Ψ⁺(b,a) + Ψ⁻(−b,a)], with Φ± = s(|00⟩ ± |11⟩), Ψ± = s(|01⟩ ± |10⟩). -/
theorem teleportation_identity (a b s : ℝ) :
    -- 000
    a * s = (s * a + s * a + 0 + 0) / 2 ∧
    -- 001
    (0 : ℝ) = (s * b + s * (-b) + 0 + 0) / 2 ∧
    -- 010
    (0 : ℝ) = (0 + 0 + s * b + s * (-b)) / 2 ∧
    -- 011
    a * s = (0 + 0 + s * a + s * a) / 2 ∧
    -- 100
    b * s = (0 + 0 + s * b - s * (-b)) / 2 ∧
    -- 101
    (0 : ℝ) = (0 + 0 + s * a - s * a) / 2 ∧
    -- 110
    (0 : ℝ) = (s * a - s * a + 0 + 0) / 2 ∧
    -- 111
    b * s = (s * b - s * (-b) + 0 + 0) / 2 := by
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

theorem intercept_resend : (1 / 2 : ℝ) * (1 / 2) = 1 / 4 := by norm_num

theorem repetition_code_helps (p : ℝ) (h0 : 0 < p) (h1 : p < 1 / 2) : 3 * p ^ 2 - 2 * p ^ 3 < p := by
  have : 0 < p * (1 - 2 * p) * (1 - p) := by
    apply mul_pos; apply mul_pos h0; linarith; linarith
  nlinarith [this]

theorem repetition_code_1pct : 3 * (0.01 : ℝ) ^ 2 - 2 * 0.01 ^ 3 = 2.98e-4 := by norm_num

theorem shor_15 : 7 ^ 4 % 15 = 1 ∧ 7 ^ 2 % 15 ≠ 1 ∧ Nat.gcd (7 ^ 2 - 1) 15 = 3 ∧ Nat.gcd (7 ^ 2 + 1) 15 = 5 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · show Nat.gcd 48 15 = 3; first | rfl | norm_num | decide
  · show Nat.gcd 50 15 = 5; first | rfl | norm_num | decide

theorem grover_N4 : Real.sin (3 * (Real.pi / 6)) ^ 2 = 1 := by
  have : 3 * (Real.pi / 6) = Real.pi / 2 := by ring
  rw [this, Real.sin_pi_div_two]; norm_num

theorem grover_million : (785 : ℝ) < Real.pi / 4 * 1000 ∧ Real.pi / 4 * 1000 < 786 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  constructor <;> linarith

end WikiPhysics.QuantumInformationScience
