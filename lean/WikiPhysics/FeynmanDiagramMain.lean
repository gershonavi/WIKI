import WikiPhysics.Basic

/-!
# Feynman diagram — דיאגרמת פיינמן

* `pairings`: 3 = 3!!, 105 = 7!!, and the split 105 = 9 + 72 + 24; `symmetry_factors`: 3/24 = 1/8, 24/1152 = 1/48, 72/1152 = 1/16.
* `pairings_four`, `pairings_eight_connected`: direct counts of the matchings of four points.
* `log_connected`: the g² coefficient of ln Z is 1/16 + 1/48 = 1/12.
* `yukawa`: u = C e^{−mr} satisfies u″ = m² u; `coulomb_limit`: for m = 0 the potential is g²/(4πr).
* `no_real_emission`: √(m² + k²) + k > m for k > 0. `r_ratio`: 3 Σ Q² = 2 for u, d, s. `range_pion`, `range_W`, `muon_pairs`.

**Experimental axioms** (published): a_e = 0.00119 ± 0.00005 (Kusch & Foley 1948; the same bar is used in `RelativisticQuantumMechanics`), and
a_e = 0.00115965218059(13) (Fan et al. 2023; as in `AnomalousMagneticMoment`).
* `one_loop_within_error_bar`: Schwinger's α/2π lies inside the bar of 1948.
* `one_loop_outside_modern`, `two_loops_outside_modern`: it is excluded by the modern value, and so is the two-loop sum with the coefficient −0.328479
  (quoted from memory). α⁻¹ = 137.036 is rounded here; the rounding changes the result by 2 parts in 10⁸, far less than the distance.

**Not checked:** the numbers of diagrams, the loop integrals, the integral Z(g) itself (numerical integration).
-/

namespace WikiPhysics.FeynmanDiagramMain

noncomputable section

theorem pairings : 3 * 1 = 3 ∧ 7 * 5 * 3 * 1 = 105 ∧ 3 * 3 + 72 + 24 = 105 ∧ 6 * 6 * 2 = 72 ∧ Nat.factorial 4 = 24 := by decide

/-- fixed-point-free involutions of four points are the pairings: there are three -/
theorem pairings_four : (Finset.univ.filter (fun s : Equiv.Perm (Fin 4) => (∀ i, s (s i) = i) ∧ ∀ i, s i ≠ i)).card = 3 := by decide +kernel

theorem symmetry_factors : (3 / 24 : ℚ) = 1 / 8 ∧ (24 / 1152 : ℚ) = 1 / 48 ∧ (72 / 1152 : ℚ) = 1 / 16 ∧ (105 / 1152 : ℚ) = 35 / 384 ∧
    2 * 2 * 2 = 8 ∧ Nat.factorial 4 * 2 = 48 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩

/-- ln(1 + a g + b g²) = a g + (b − a²/2) g² + … -/
theorem log_connected : (35 / 384 : ℚ) - (-1 / 8) ^ 2 / 2 = 1 / 12 ∧ (1 / 16 : ℚ) + 1 / 48 = 1 / 12 := by norm_num

theorem partial_sums : |1 - 0.1 / 8 + 35 / 384 * 0.1 ^ 2 - (0.98841 : ℝ)| < 0.00001 ∧ |1 - 1 / 8 + 35 / 384 - (0.966 : ℝ)| < 0.001 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

theorem yukawa (C m r : ℝ) : HasDerivAt (fun x => C * Real.exp (-m * x)) (-m * (C * Real.exp (-m * r))) r ∧
    HasDerivAt (fun x => -m * (C * Real.exp (-m * x))) (m ^ 2 * (C * Real.exp (-m * r))) r := by
  have h0 : HasDerivAt (fun x : ℝ => -m * x) (-m) r := by simpa using (hasDerivAt_id' r).const_mul (-m)
  have h1 := (h0.exp).const_mul C
  constructor
  · convert h1 using 1; ring
  · convert h1.const_mul (-m) using 1; ring

theorem coulomb_limit (g r : ℝ) : g ^ 2 / (4 * Real.pi) * (Real.exp (-0 * r) / r) = g ^ 2 / (4 * Real.pi * r) := by
  simp
  ring

theorem no_real_emission (m k : ℝ) (hm : 0 ≤ m) (hk : 0 < k) : m < Real.sqrt (m ^ 2 + k ^ 2) + k := by
  have h : m ≤ Real.sqrt (m ^ 2 + k ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  linarith

theorem r_ratio : 3 * ((2 / 3 : ℚ) ^ 2 + (1 / 3) ^ 2 + (1 / 3) ^ 2) = 2 := by norm_num

theorem range_pion : |197.327 / 139.57 - (1.414 : ℝ)| < 0.001 ∧ |197.327 / 80369 - (0.002455 : ℝ)| < 0.000001 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

/-- 4πα²/3 · (ħc)² in nb GeV², with (ħc)² = 389379.3 nb GeV² -/
theorem muon_pairs : (86.8 : ℝ) < 4 * Real.pi / (3 * 137.036 ^ 2) * 389379.3 ∧ 4 * Real.pi / (3 * 137.036 ^ 2) * 389379.3 < (86.9 : ℝ) := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have key : 4 * Real.pi / (3 * 137.036 ^ 2) * 389379.3 = Real.pi * (4 * 389379.3 / (3 * 137.036 ^ 2)) := by ring
  have c1 : (27.646 : ℝ) < 4 * 389379.3 / (3 * 137.036 ^ 2) := by norm_num
  have c2 : (4 * 389379.3 / (3 * 137.036 ^ 2) : ℝ) < 27.647 := by norm_num
  rw [key]
  constructor
  · calc (86.8 : ℝ) < 3.141592 * 27.646 := by norm_num
      _ < Real.pi * (4 * 389379.3 / (3 * 137.036 ^ 2)) := mul_lt_mul'' h1 c1 (by norm_num) (by norm_num)
  · calc Real.pi * (4 * 389379.3 / (3 * 137.036 ^ 2)) < 3.141593 * 27.647 := mul_lt_mul'' h2 c2 Real.pi_pos.le (by norm_num)
      _ < 86.9 := by norm_num

/-! ### The magnet of the electron -/

axiom a_1948 : ℝ
axiom a_1948_bar : (pm 0.00119 0.00005).mem a_1948
axiom a_2023 : ℝ
axiom a_2023_bar : (pm 0.00115965218059 0.00000000000013).mem a_2023

def one_loop : ℝ := 1 / (2 * Real.pi * 137.036)

theorem one_loop_bounds : (0.0011614096 : ℝ) < one_loop ∧ one_loop < (0.0011614099 : ℝ) := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  have hp : 0 < 2 * Real.pi * 137.036 := by positivity
  unfold one_loop
  constructor
  · rw [lt_div_iff₀ hp]
    calc (0.0011614096 : ℝ) * (2 * Real.pi * 137.036) = Real.pi * (0.0011614096 * 2 * 137.036) := by ring
      _ < 3.14159265358979323847 * (0.0011614096 * 2 * 137.036) := mul_lt_mul_of_pos_right h2 (by norm_num)
      _ < 1 := by norm_num
  · rw [div_lt_iff₀ hp]
    calc (1 : ℝ) < 3.14159265358979323846 * (0.0011614099 * 2 * 137.036) := by norm_num
      _ < Real.pi * (0.0011614099 * 2 * 137.036) := mul_lt_mul_of_pos_right h1 (by norm_num)
      _ = 0.0011614099 * (2 * Real.pi * 137.036) := by ring

theorem one_loop_within_error_bar : (pm 0.00119 0.00005).mem one_loop := by
  obtain ⟨a, b⟩ := one_loop_bounds
  constructor
  · exact le_trans (by norm_num) a.le
  · exact le_trans b.le (by norm_num)

theorem one_loop_outside_modern : a_2023 + 0.0000017 < one_loop := by
  obtain ⟨a, _⟩ := one_loop_bounds
  have h : a_2023 ≤ (0.0011596521808 : ℝ) := le_trans a_2023_bar.2 (by norm_num)
  linarith

/-- (α/π)² = 4 · one_loop² -/
def two_loops : ℝ := one_loop - 0.328479 * (4 * one_loop ^ 2)

theorem two_loops_outside_modern : two_loops + 0.00000001 < a_2023 := by
  obtain ⟨a, b⟩ := one_loop_bounds
  have h : (0.0011596521804 : ℝ) ≤ a_2023 := le_trans (by norm_num) a_2023_bar.1
  have h2 : (0.0011614096 : ℝ) ^ 2 < one_loop ^ 2 := pow_lt_pow_left₀ a (by norm_num) (by norm_num)
  unfold two_loops
  nlinarith

end

end WikiPhysics.FeynmanDiagramMain
