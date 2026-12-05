import WikiPhysics.Basic

/-!
# Entropy (energy dispersal)

Checks for the Hebrew article "אנטרופיה (פיזור אנרגיה)":

* Einstein solid: `q` quanta among `N` oscillators can be arranged in `C(q+N-1, q)` ways;
  for two three-oscillator solids sharing 6 quanta the products `Ω_A Ω_B` are
  28, 63, 90, 100, 90, 63, 28 — largest for the even split — and they add up to `C(11,6) = 462`,
  the multiplicity of the combined solid;
* heat `q` added at temperature `T` raises the entropy by `q/T`: 1000 J gives 3.66 J/K at 0 °C
  and 1.67 J/K at 600 K;
* particle in a box: `E_n = n² h²/(8 m L²)`; doubling `L` divides every level by 4;
* free expansion of one mole into twice the volume: `ΔS = R ln 2 ≈ 5.76 J/K`;
* Boltzmann populations: the ratio `exp(-ΔE/kT)` grows with `T` (energy spreads to higher levels).
-/

namespace WikiPhysics.EntropyDispersal

open WikiPhysics

/-! ## Einstein solids -/

/-- Number of ways to share `q` quanta among `N` oscillators. -/
def omega (N q : ℕ) : ℕ := Nat.choose (q + N - 1) q

theorem omega_small : omega 3 0 = 1 ∧ omega 3 1 = 3 ∧ omega 3 2 = 6 ∧ omega 3 3 = 10 ∧
    omega 3 4 = 15 ∧ omega 3 5 = 21 ∧ omega 3 6 = 28 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Products `Ω_A(q_A) Ω_B(6 - q_A)` for two three-oscillator solids. -/
theorem shares : (List.range 7).map (fun a => omega 3 a * omega 3 (6 - a)) =
    [28, 63, 90, 100, 90, 63, 28] := by decide

/-- The even split is the most probable one. -/
theorem even_split_max : ∀ a ∈ List.range 7, omega 3 a * omega 3 (6 - a) ≤ 100 := by decide

/-- The microstates of the parts add up to the microstates of the whole (Vandermonde). -/
theorem total_microstates :
    ((List.range 7).map (fun a => omega 3 a * omega 3 (6 - a))).sum = omega 6 6 ∧
    omega 6 6 = 462 := by
  constructor <;> decide

/-- Probability of the even split: 100/462 ≈ 21.6 %, against 28/462 ≈ 6 % for "all in one". -/
theorem even_split_prob : (0.216 : ℝ) < 100 / 462 ∧ (100 : ℝ) / 462 < 0.217 ∧
    (28 : ℝ) / 462 < 0.061 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-! ## q/T -/

theorem q_over_T : (3.66 : ℝ) < 1000 / 273.15 ∧ (1000 : ℝ) / 273.15 < 3.67 ∧
    (1.66 : ℝ) < 1000 / 600 ∧ (1000 : ℝ) / 600 < 1.67 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- The same heat gives a larger entropy increase at a lower temperature. -/
theorem colder_more (q T1 T2 : ℝ) (hq : 0 < q) (h1 : 0 < T1) (h12 : T1 < T2) : q / T2 < q / T1 :=
  div_lt_div_of_pos_left hq h1 h12

/-! ## Particle in a box -/

noncomputable def level (n m L : ℝ) : ℝ := n ^ 2 * h ^ 2 / (8 * m * L ^ 2)

theorem double_box (n m L : ℝ) (hm : m ≠ 0) (hL : L ≠ 0) :
    level n m (2 * L) = level n m L / 4 := by
  unfold level
  have hh : h ≠ 0 := by norm_num [h]
  field_simp <;> ring

/-! ## Free expansion -/

/-- One mole doubling its volume at constant temperature: `R ln 2 ≈ 5.76 J/K`. -/
theorem free_expansion : 5.76 < R * Real.log 2 ∧ R * Real.log 2 < 5.77 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have hR : R = 8.31446261815324 := by norm_num [R, kB, NA]
  rw [hR]; constructor <;> nlinarith

/-! ## Boltzmann populations -/

/-- The population ratio `exp(-ΔE/(k T))` of an upper to a lower level increases with `T`. -/
theorem population_increases (dE k T1 T2 : ℝ) (hE : 0 < dE) (hk : 0 < k) (h1 : 0 < T1)
    (h12 : T1 < T2) : Real.exp (-dE / (k * T1)) < Real.exp (-dE / (k * T2)) := by
  apply Real.exp_lt_exp.mpr
  have a : 0 < k * T1 := mul_pos hk h1
  have b : k * T1 < k * T2 := mul_lt_mul_of_pos_left h12 hk
  have c : dE / (k * T2) < dE / (k * T1) := div_lt_div_of_pos_left hE a b
  rw [neg_div, neg_div]; linarith

end WikiPhysics.EntropyDispersal
