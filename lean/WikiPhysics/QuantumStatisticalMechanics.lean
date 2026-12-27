import Mathlib

/-!
# Quantum statistical mechanics — מכניקה סטטיסטית קוונטית

* `gibbs_inequality`: Σ p ln(q/p) ≤ 0 for positive distributions, the step behind the maximum-entropy proof.
* `gibbs_state_maximal`: with ln qᵢ = −βEᵢ − ln Z, every p obeys −Σ p ln p ≤ β Σ pE + ln Z.
* `two_level`: p = 1/(1+e) and p(1 − p) at kT = Δ.
* `oscillator_sum`: Σ rⁿ = 1/(1 − r); `kms_trace`: the cyclic-trace step of the KMS condition.
* `counting`: 4, 3 and 1 states for two particles in two levels.
* `nitrogen_theory`: C_P(N₂, 300 K) = (7/2)R + R·c_vib lies between 29.10 and 29.13 J/(mol K).

One experimental axiom: C_P(N₂, 300 K) = 29.12 ± 0.03 J/(mol K). The central value is the NIST-type tabulated
one, quoted from memory; the bar ±0.03 is OURS. `nitrogen_within_error_bar`, `classical_excluded`.
-/

namespace WikiPhysics.QuantumStatisticalMechanics

noncomputable section

open Real Finset

theorem gibbs_inequality {n : ℕ} (p q : Fin n → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1) : ∑ i, p i * Real.log (q i / p i) ≤ 0 := by
  have h : ∀ i ∈ (Finset.univ : Finset (Fin n)), p i * Real.log (q i / p i) ≤ q i - p i := by
    intro i _
    have l := Real.log_le_sub_one_of_pos (div_pos (hq i) (hp i))
    have m := mul_le_mul_of_nonneg_left l (hp i).le
    have e : p i * (q i / p i - 1) = q i - p i := by
      have hne := (hp i).ne'
      first | (field_simp; ring) | field_simp
    linarith
  have s := Finset.sum_le_sum h
  rw [Finset.sum_sub_distrib, sp, sq] at s
  linarith

theorem gibbs_state_maximal {n : ℕ} (p q E : Fin n → ℝ) (b lnZ : ℝ) (hp : ∀ i, 0 < p i)
    (hq : ∀ i, 0 < q i) (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1)
    (hg : ∀ i, Real.log (q i) = -(b * E i) - lnZ) :
    -∑ i, p i * Real.log (p i) ≤ b * ∑ i, p i * E i + lnZ := by
  have h := gibbs_inequality p q hp hq sp sq
  have e : ∑ i, p i * Real.log (q i / p i)
      = -(b * ∑ i, p i * E i) - lnZ * ∑ i, p i - ∑ i, p i * Real.log (p i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_div (hq i).ne' (hp i).ne', hg i]; ring
  rw [e, sp] at h
  linarith

theorem two_level :
    (0.2689 : ℝ) < 1 / (1 + Real.exp 1) ∧ 1 / (1 + Real.exp 1) < 0.2690 := by
  have a := Real.exp_one_gt_d9
  have b := Real.exp_one_lt_d9
  have p : (0 : ℝ) < 1 + Real.exp 1 := by positivity
  constructor
  · rw [lt_div_iff₀ p]; linarith
  · rw [div_lt_iff₀ p]; linarith

theorem two_level_heat : (0.196 : ℝ) < 0.2689 * (1 - 0.2690) ∧ 0.2690 * (1 - 0.2689) < (0.197 : ℝ) := by
  constructor <;> norm_num

theorem oscillator_sum (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) : ∑' n : ℕ, r ^ n = (1 - r)⁻¹ :=
  tsum_geometric_of_lt_one h0 h1

/-- Tr(ρ A B) = Tr(B ρ A), and ρ A = A′ ρ turns it into Tr(ρ B A′) -/
theorem kms_trace {n : ℕ} (r A A' B : Matrix (Fin n) (Fin n) ℂ) (h : r * A = A' * r) :
    Matrix.trace (r * A * B) = Matrix.trace (r * (B * A')) := by
  rw [h, Matrix.trace_mul_comm (A' * r) B, ← Matrix.mul_assoc B A' r, Matrix.trace_mul_comm (B * A') r]

theorem counting : 2 ^ 2 = 4 ∧ Nat.choose (2 + 2 - 1) 2 = 3 ∧ Nat.choose 2 2 = 1 := by
  refine ⟨by norm_num, by decide, by decide⟩

/-- vibrational heat capacity / R as a function of w = e^{−x} -/
def cvib (x : ℝ) : ℝ := x ^ 2 * Real.exp (-x) / (1 - Real.exp (-x)) ^ 2

theorem cvib_small : 0 ≤ cvib (3352 / 300) ∧ cvib (3352 / 300) < 0.0022 := by
  have e1 := Real.exp_one_gt_d9
  have big : (59000 : ℝ) < Real.exp (3352 / 300) := by
    have h11 : Real.exp 11 = Real.exp 1 ^ 11 := by
      rw [← Real.exp_nat_mul]; norm_num
    have a : (2.718 : ℝ) ^ 11 < Real.exp 1 ^ 11 := by
      have e2 : (2.718 : ℝ) < Real.exp 1 := by linarith
      gcongr
    have b : Real.exp 11 < Real.exp (3352 / 300) := Real.exp_lt_exp.mpr (by norm_num)
    have c : (59000 : ℝ) < 2.718 ^ 11 := by norm_num
    linarith
  have hw0 : 0 < Real.exp (-(3352 / 300 : ℝ)) := Real.exp_pos _
  have hw : Real.exp (-(3352 / 300 : ℝ)) < 1 / 59000 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) big
  have hd : (0.99 : ℝ) < (1 - Real.exp (-(3352 / 300 : ℝ))) ^ 2 := by
    nlinarith [sq_nonneg (Real.exp (-(3352 / 300 : ℝ)))]
  unfold cvib
  constructor
  · positivity
  · rw [div_lt_iff₀ (by linarith)]
    have : (3352 / 300 : ℝ) ^ 2 * Real.exp (-(3352 / 300 : ℝ)) < (3352 / 300) ^ 2 * (1 / 59000) :=
      mul_lt_mul_of_pos_left hw (by norm_num)
    have c2 : (3352 / 300 : ℝ) ^ 2 * (1 / 59000) < 0.002178 := by norm_num
    refine lt_trans this (lt_trans c2 ?_)
    linarith

def CP : ℝ := 8.314463 * (7 / 2 + cvib (3352 / 300))

theorem nitrogen_theory : (29.10 : ℝ) < CP ∧ CP < 29.13 := by
  obtain ⟨a, b⟩ := cvib_small
  unfold CP
  constructor <;> nlinarith

/-- measured molar heat capacity of N₂ at constant pressure, 300 K, in J/(mol K) -/
axiom CPexp : ℝ
/-- 29.12 with our bar ±0.03 -/
axiom CPexp_bar : |CPexp - 29.12| ≤ 0.03

theorem nitrogen_within_error_bar : |CP - 29.12| ≤ 0.03 := by
  obtain ⟨a, b⟩ := nitrogen_theory
  rw [abs_le]; constructor <;> linarith

theorem classical_excluded : CPexp ≠ 9 / 2 * 8.314463 := by
  intro h
  have b := (abs_le.mp CPexp_bar).2
  rw [h] at b
  norm_num at b

end

end WikiPhysics.QuantumStatisticalMechanics
