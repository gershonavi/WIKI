import WikiPhysics.Basic

/-!
# Entropy as an arrow of time

Checks for the Hebrew article "האנטרופיה כחץ הזמן":

* Clausius's numerical example: `Q (1/T₂ - 1/T₁) = 50 (1/1 - 1/100) = 49.5`, and the sign of
  `Q(1/T₂ - 1/T₁)` for heat flowing from hot to cold;
* waiting for all `N` molecules to gather in one half: with one attempt every 0.1 ns, `2¹⁰ τ` is
  about a tenth of a microsecond, but `2¹⁰⁰ τ` exceeds the age of the universe (4.35 × 10¹⁷ s);
* the Kac ring with 5 sites and 3 markers (at 0, 1, 3): the dynamics is deterministic and
  reversible; after 5 steps every colour is flipped (odd number of markers), after 10 steps
  every initial state recurs exactly;
* the Ehrenfest urn: the mean fraction in the left half obeys `x_{t+1} - 1/2 = (1 - 2/N)(x_t - 1/2)`;
* two perfectly correlated bits: joint entropy `ln 2`, marginal entropies `ln 2` each,
  mutual information `ln 2`.
-/

namespace WikiPhysics.EntropyArrow

open WikiPhysics

/-! ## Clausius's example -/

theorem clausius_example : (50 : ℝ) * (1 / 1 - 1 / 100) = 49.5 := by norm_num

theorem hot_to_cold (Q T1 T2 : ℝ) (hQ : 0 < Q) (h2 : 0 < T2) (h21 : T2 < T1) :
    0 < Q * (1 / T2 - 1 / T1) := by
  have : 1 / T1 < 1 / T2 := one_div_lt_one_div_of_lt h2 h21
  nlinarith

/-! ## Waiting for un-mixing -/

theorem wait_ten : (2 : ℝ) ^ 10 * 1e-10 < 1.1e-7 := by norm_num

theorem wait_hundred : (4.35e17 : ℝ) < 2 ^ 100 * 1e-10 := by norm_num

/-! ## The Kac ring (5 sites, markers at 0, 1, 3) -/

/-- Marker on the edge leaving site `j`. -/
def marker (j : Fin 5) : Bool := (j == 0) || (j == 1) || (j == 3)

/-- One step: every ball moves one site forward and changes colour if it crosses a marker. -/
def step (s : Fin 5 → Bool) : Fin 5 → Bool := fun i => s (i - 1) != marker (i - 1)

/-- The step can be undone exactly (time reversal). -/
def unstep (s : Fin 5 → Bool) : Fin 5 → Bool := fun i => s (i + 1) != marker i

theorem reversible : ∀ a b c d e : Bool,
    unstep (step ![a, b, c, d, e]) = ![a, b, c, d, e] := by decide

/-- After `N = 5` steps every colour is flipped: three markers, an odd number. -/
theorem half_period : ∀ a b c d e : Bool,
    step^[5] ![a, b, c, d, e] = ![!a, !b, !c, !d, !e] := by decide

/-- After `2N = 10` steps every state recurs exactly. -/
theorem recurrence : ∀ a b c d e : Bool,
    step^[10] ![a, b, c, d, e] = ![a, b, c, d, e] := by decide

/-! ## Ehrenfest urn -/

/-- Mean number on the left: `L' = L - L/N + (N - L)/N`; in terms of `x = L/N`,
`x' - 1/2 = (1 - 2/N)(x - 1/2)`. -/
theorem ehrenfest (N L : ℝ) (hN : N ≠ 0) :
    (L - L / N + (N - L) / N) / N - 1 / 2 = (1 - 2 / N) * (L / N - 1 / 2) := by
  field_simp
  ring

/-! ## Correlations -/

/-- Two perfectly correlated fair bits: each marginal entropy and the joint entropy equal
`H = -2 · (1/2) ln(1/2)`, and `H(A) + H(B) - H(A,B) = ln 2`. -/
theorem mutual_information :
    -(2 * ((1 / 2 : ℝ) * Real.log (1 / 2))) + -(2 * ((1 / 2 : ℝ) * Real.log (1 / 2))) -
      -(2 * ((1 / 2 : ℝ) * Real.log (1 / 2))) = Real.log 2 := by
  rw [one_div, Real.log_inv]; ring

end WikiPhysics.EntropyArrow
