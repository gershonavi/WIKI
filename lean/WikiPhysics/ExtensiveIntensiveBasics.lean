import Mathlib

/-!
# Intensive and extensive properties — גדלים אקסטנסיביים ואינטנסיביים

No experimental axiom: the statements are about scaling, and the tabulated entropy of argon is itself a calculated value.

* `ratio_intensive`: a ratio of two extensive quantities is intensive.
* `euler`: if U(sS, sV, sN) = s·U(S, V, N) for all s, and the derivative of the left side at s = 1 is TS − pV + μN, then U = TS − pV + μN.
* `gibbs_duhem`: the differential identities leave S dT − V dp + N dμ = 0.
* `gas_entropy_extensive`: N(ln(V/N) + c) doubles with the system; `naive_entropy_excess`: N(ln V + c) exceeds twice its value by 2N ln 2.
* `mixing`: litres of water; `drop`, `resistors`, `reactor`, `surface`: worked numbers.
-/

namespace WikiPhysics.ExtensiveIntensiveBasics

noncomputable section

theorem ratio_intensive (X Y s : ℝ) (hs : s ≠ 0) : (s * X) / (s * Y) = X / Y := mul_div_mul_left X Y hs

theorem euler (U : ℝ → ℝ → ℝ → ℝ) (S V N T p mu : ℝ) (h : ∀ s, U (s * S) (s * V) (s * N) = s * U S V N)
    (hd : HasDerivAt (fun s => U (s * S) (s * V) (s * N)) (T * S - p * V + mu * N) 1) : U S V N = T * S - p * V + mu * N := by
  have e : (fun s => U (s * S) (s * V) (s * N)) = fun s => s * U S V N := funext h
  rw [e] at hd
  have h2 : HasDerivAt (fun s : ℝ => s * U S V N) (1 * U S V N) 1 := (hasDerivAt_id' (1 : ℝ)).mul_const (U S V N)
  have := h2.unique hd
  linarith

theorem gibbs_duhem (S V N T p mu dS dV dN dT dp dmu dU : ℝ)
    (h1 : dU = T * dS - p * dV + mu * dN)
    (h2 : dU = (T * dS + S * dT) - (p * dV + V * dp) + (mu * dN + N * dmu)) : S * dT - V * dp + N * dmu = 0 := by linarith

theorem gas_entropy_extensive (N V c : ℝ) (hN : N ≠ 0) :
    (2 * N) * (Real.log ((2 * V) / (2 * N)) + c) = 2 * (N * (Real.log (V / N) + c)) := by
  have : (2 * V) / (2 * N) = V / N := mul_div_mul_left V N two_ne_zero
  rw [this]; ring

theorem naive_entropy_excess (N V c : ℝ) (hV : 0 < V) :
    (2 * N) * (Real.log (2 * V) + c) - 2 * (N * (Real.log V + c)) = 2 * N * Real.log 2 := by
  rw [Real.log_mul two_ne_zero (ne_of_gt hV)]; ring

theorem mixing : ((80 : ℝ) + 20) / 2 = 50 ∧ ((80 : ℝ) + 2 * 20) / 3 = 40 := by constructor <;> norm_num

/-- surface energy over the heat of vaporisation of a drop: 3σ/(rL) -/
theorem drop : (0.086 : ℝ) < 3 * 0.072 / (1e-9 * 2.5e9) ∧ (3 : ℝ) * 0.072 / (1e-9 * 2.5e9) < 0.087 ∧ (3 : ℝ) * 0.072 / (1e-6 * 2.5e9) < 1e-4 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem resistors : (10 : ℝ) + 10 = 20 ∧ (1 : ℝ) / (1 / 10 + 1 / 10) = 5 := by constructor <;> norm_num

/-- the side of a 10 m³ cube is between 2.154 and 2.155 m; area per volume is 6/side, against 60 for one litre -/
theorem reactor : (2.154 : ℝ) ^ 3 < 10 ∧ (10 : ℝ) < 2.155 ^ 3 ∧ (21.5 : ℝ) < 60 / (6 / 2.154) ∧ (60 : ℝ) / (6 / 2.155) < 21.6 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- 2^(2/3) = 1.587…: its cube is 4 -/
theorem surface : (1.587 : ℝ) ^ 3 < 4 ∧ (4 : ℝ) < 1.588 ^ 3 := by constructor <;> norm_num

/-- pressure doubling at 293 K raises the chemical potential by about 17.5 meV -/
theorem potential_step : 0.0174 < 8.617e-5 * 293 * Real.log 2 ∧ 8.617e-5 * 293 * Real.log 2 < 0.0176 := by
  constructor <;> nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

end

end WikiPhysics.ExtensiveIntensiveBasics
