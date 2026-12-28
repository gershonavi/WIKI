import WikiPhysics.Basic

/-!
# Density matrix — מטריצת צפיפות

* `same_state`: ½|H⟩⟨H| + ½|V⟩⟨V| = ½|+⟩⟨+| + ½|−⟩⟨−|.
* `diagonal_polarizer`: ⟨+|ρ|+⟩ for the two lamps.
* `mixture`, `mixture_purity`, `mixture_eigenvalues`: half |0⟩ and half |+⟩.
* `bloch_det`, `bloch_purity`, `bloch_eigenvalue`, `bloch_positive`: the Bloch ball.
* `bell_partial_trace`: the reduced state of (|00⟩ + |11⟩)/√2, entries 1/2, 0, 0, 1/2.
* `populations_constant`: the diagonal of [H, ρ] vanishes for a diagonal H.
* `decoherence_100`, `proton_x`.

**Experimental axiom, published bar:** the CHSH value S = 2.73 ± 0.02 of Weihs et al. 1998. `chsh_within_error_bar`: 2√2 · 0.97 is inside
(the visibility "about 97 %" is published without an uncertainty). `local_bound_excluded`.
The proton frequency 127.7 MHz at 3 T is from memory.

**Not proved here:** the entropies, Gleason's theorem, T₂ ≤ 2T₁.
-/

namespace WikiPhysics.DensityMatrixBasics

noncomputable section

axiom S : ℝ
axiom S_bar : (pm 2.73 0.02).mem S

abbrev M2 := Matrix (Fin 2) (Fin 2) ℚ

theorem same_state : (1 / 2 : ℚ) • (!![1, 0; 0, 0] : M2) + (1 / 2 : ℚ) • !![0, 0; 0, 1] =
    (1 / 2 : ℚ) • !![1 / 2, 1 / 2; 1 / 2, 1 / 2] + (1 / 2 : ℚ) • !![1 / 2, -1 / 2; -1 / 2, 1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- ⟨+|ρ|+⟩ is half the sum of the four entries -/
theorem diagonal_polarizer : ((1 / 2 : ℚ) + 0 + 0 + 1 / 2) / 2 = 1 / 2 ∧ ((1 / 2 : ℚ) + 1 / 2 + 1 / 2 + 1 / 2) / 2 = 1 := by norm_num

theorem mixture : (1 / 2 : ℚ) • (!![1, 0; 0, 0] : M2) + (1 / 2 : ℚ) • !![1 / 2, 1 / 2; 1 / 2, 1 / 2] = !![3 / 4, 1 / 4; 1 / 4, 1 / 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

theorem mixture_purity : (3 / 4 : ℚ) ^ 2 + 3 * (1 / 4) ^ 2 = 3 / 4 := by norm_num

/-- both roots of λ² − λ + 1/8 -/
theorem mixture_eigenvalues (s : ℝ) (h : s ^ 2 = 1 / 2) : ((1 + s) / 2) ^ 2 - (1 + s) / 2 + 1 / 8 = 0 ∧ ((1 - s) / 2) ^ 2 - (1 - s) / 2 + 1 / 8 = 0 := by
  constructor <;> linear_combination h / 4

theorem bloch_det (x y z : ℝ) : (1 + z) / 2 * ((1 - z) / 2) - (x ^ 2 + y ^ 2) / 4 = (1 - (x ^ 2 + y ^ 2 + z ^ 2)) / 4 := by ring

theorem bloch_purity (x y z : ℝ) : ((1 + z) / 2) ^ 2 + ((1 - z) / 2) ^ 2 + 2 * ((x ^ 2 + y ^ 2) / 4) = (1 + (x ^ 2 + y ^ 2 + z ^ 2)) / 2 := by ring

theorem bloch_eigenvalue (r : ℝ) : (1 + r) / 2 + (1 - r) / 2 = 1 ∧ (1 + r) / 2 * ((1 - r) / 2) = (1 - r ^ 2) / 4 := by constructor <;> ring

theorem bloch_positive (r : ℝ) (hr : 0 ≤ r) : 0 ≤ (1 - r) / 2 ↔ r ≤ 1 := by constructor <;> intro h <;> linarith

theorem bloch_example : (0.5 : ℝ) ^ 2 + 0.5 ^ 2 = 0.5 ∧ (1 + 0.5 : ℝ) / 2 = 0.75 := by norm_num

/-- amplitudes ψ(a, b) = c if a = b, else 0, with c² = 1/2 -/
theorem bell_partial_trace (c : ℝ) (h : c ^ 2 = 1 / 2) : c * c + 0 * 0 = 1 / 2 ∧ c * 0 + 0 * c = 0 ∧ 0 * 0 + c * c = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith [sq c]

theorem populations_constant (e1 e2 a b c' d : ℝ) :
    ((!![e1, 0; 0, e2] : Matrix (Fin 2) (Fin 2) ℝ) * !![a, b; c', d] - !![a, b; c', d] * !![e1, 0; 0, e2]) 0 0 = 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem decoherence_100 : (2.6e-5 : ℝ) < 0.9 ^ 100 ∧ (0.9 : ℝ) ^ 100 < 2.7e-5 := by constructor <;> norm_num

theorem proton_x : (9.8e-6 : ℝ) < WikiPhysics.h * 127.7e6 / (2 * kB * 310) ∧ WikiPhysics.h * 127.7e6 / (2 * kB * 310) < 9.9e-6 := by
  unfold WikiPhysics.h kB; constructor <;> norm_num

theorem sqrt_two_bounds : (1.4142 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.4143 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem chsh_within_error_bar : (pm 2.73 0.02).mem (2 * Real.sqrt 2 * 0.97) := by
  obtain ⟨a, b⟩ := sqrt_two_bounds
  constructor
  · show (2.73 : ℝ) - 0.02 ≤ _; linarith
  · show _ ≤ (2.73 : ℝ) + 0.02; linarith

theorem local_bound_excluded : 2 < S := by
  obtain ⟨a, b⟩ := S_bar
  dsimp only [pm] at a
  linarith

end

end WikiPhysics.DensityMatrixBasics
