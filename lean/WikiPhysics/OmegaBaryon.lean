import WikiPhysics.Basic

/-!
# Omega baryon (בריון אומגה)

Experiment (axioms, Particle Data Group 2025/2026 unless stated, published errors):
* `m`: mass 1672.45 ± 0.29 MeV; `m64`: 1686 ± 12 MeV (Barnes et al. 1964);
* `mu`: magnetic moment -2.02 ± 0.05 nuclear magnetons; `b0`, `b1`: branching fractions 24.3 ± 0.7 % and 8.55 ± 0.33 %.

Results:
* `equal_spacing_within_error_bar`: the equal-spacing prediction 1684.1 MeV lies in the 1964 bar;
* `equal_spacing_outside_error_bar`: it lies outside today's bar, by less than 1 % (`equal_spacing_close`);
* `strong_decay_closed`: the lightest channel with strangeness -3 is heavier than Ω⁻;
* `additive_moment_outside_error_bar`: `3 μ_s` with `μ_s = -0.613` misses the measured moment;
* `isospin_rule_outside_error_bar`: the measured ratio of the two pion channels exceeds 2;
* `colour_swap`: the colour wave function changes sign under exchange (checked on the permutation sign);
* `two_colours`: three quarks with only two colours always include two of the same colour.
The averaged masses of Σ(1385) and Ξ(1530), and the masses of the decay products, are inserted at their central values.
* `decuplet_linear`: with I = 1 + Y/2 the quadratic Gell-Mann–Okubo term is 2 + 3Y/2; `octet`; `width`; `strange_mass`; `decay_momentum` checks the energies.
-/

namespace WikiPhysics.OmegaBaryon

noncomputable section

axiom m : ℝ
axiom m_bar : (pm 1672.45 0.29).mem m
axiom m64 : ℝ
axiom m64_bar : (pm 1686 12).mem m64

/-- continue the row masses with the mean step -/
def pred : ℝ := 1533.4 + (1533.4 - 1232) / 2

theorem pred_val : pred = 1684.1 := by unfold pred; norm_num

theorem equal_spacing_within_error_bar : (pm 1686 12).mem pred := by
  rw [pred_val]; constructor
  · show (1686 : ℝ) - 12 ≤ 1684.1
    norm_num
  · show (1684.1 : ℝ) ≤ 1686 + 12
    norm_num

theorem equal_spacing_outside_error_bar : m < pred := by
  have : m ≤ (1672.45 : ℝ) + 0.29 := m_bar.2
  rw [pred_val]; linarith

theorem equal_spacing_close : pred - m < 0.01 * m := by
  have : (1672.45 : ℝ) - 0.29 ≤ m := m_bar.1
  rw [pred_val]; linarith

theorem strong_decay_closed : m < 1314.86 + 493.677 ∧ 1115.683 + 493.677 < m ∧ 1314.86 + 139.570 < m := by
  have a : (1672.45 : ℝ) - 0.29 ≤ m := m_bar.1
  have b : m ≤ (1672.45 : ℝ) + 0.29 := m_bar.2
  refine ⟨?_, ?_, ?_⟩ <;> linarith

axiom mu : ℝ
axiom mu_bar : (pm (-2.02) 0.05).mem mu

theorem additive_moment_outside_error_bar : mu < 3 * (-0.613) := by
  have : mu ≤ (-2.02 : ℝ) + 0.05 := mu_bar.2
  linarith

axiom b0 : ℝ
axiom b0_bar : (pm 24.3 0.7).mem b0
axiom b1 : ℝ
axiom b1_bar : (pm 8.55 0.33).mem b1

theorem isospin_rule_outside_error_bar : 2 * b1 < b0 := by
  have h0 : (24.3 : ℝ) - 0.7 ≤ b0 := b0_bar.1
  have h1 : b1 ≤ (8.55 : ℝ) + 0.33 := b1_bar.2
  linarith

/-! ## Colour -/

/-- coefficient of the colour state `σ 0, σ 1, σ 2` -/
def colour (σ : Equiv.Perm (Fin 3)) : ℤ := Equiv.Perm.sign σ

theorem colour_swap (σ : Equiv.Perm (Fin 3)) (i j : Fin 3) (h : i ≠ j) :
    colour (σ * Equiv.swap i j) = -colour σ := by
  unfold colour
  rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap h]
  simp

theorem two_colours (f : Fin 3 → Fin 2) : ∃ i j, i ≠ j ∧ f i = f j := by
  apply Fintype.exists_ne_map_eq_of_card_lt
  simp

/-! ## Worked numbers -/

theorem threshold : (3182 : ℝ) < (2663.738 ^ 2 - 493.677 ^ 2 - 938.272 ^ 2) / (2 * 938.272) ∧
    (2663.738 ^ 2 - 493.677 ^ 2 - 938.272 ^ 2) / (2 * 938.272) < (3183 : ℝ) := by norm_num

theorem path : (2.9 : ℝ) < 2000 / 1672.45 * 2.461 ∧ (2000 / 1672.45 * 2.461 : ℝ) < (3 : ℝ) := by norm_num

/-- momentum in `Ω → Λ K`: `p² = (M² - s²)(M² - d²)/(4M²)` -/
theorem momentum : (211 : ℝ) ^ 2 < (1672.45 ^ 2 - 1609.36 ^ 2) * (1672.45 ^ 2 - 622.006 ^ 2) / (4 * 1672.45 ^ 2) ∧
    (1672.45 ^ 2 - 1609.36 ^ 2) * (1672.45 ^ 2 - 622.006 ^ 2) / (4 * 1672.45 ^ 2) < (212 : ℝ) ^ 2 := by norm_num

/-- the two values for the mass of Ω_b differ by more than six combined errors -/
theorem omega_b : (6 : ℝ) ^ 2 * (16.4 ^ 2 + 6.8 ^ 2) < (6165 - 6054.4) ^ 2 := by norm_num

theorem decuplet_linear (Y : ℝ) : (1 + Y / 2) * ((1 + Y / 2) + 1) - Y ^ 2 / 4 = 2 + 3 / 2 * Y := by ring
theorem octet : |((939 + 1318) / 2 : ℝ) / ((3 * 1116 + 1193) / 4) - 1| < 0.006 := by rw [abs_lt]; constructor <;> norm_num
theorem width : |(6.582e-22 / 8.21e-11 : ℝ) - 8.0e-12| < 0.1e-12 := by rw [abs_lt]; constructor <;> norm_num
theorem strange_mass : |(938.272 / 3 / 0.613 : ℝ) - 510| < 1 := by rw [abs_lt]; constructor <;> norm_num
theorem decay_momentum : (1135.4 : ℝ) ^ 2 < 1115.683 ^ 2 + 211 ^ 2 ∧ (1115.683 ^ 2 + 211 ^ 2 : ℝ) < 1135.6 ^ 2 ∧
    (536.8 : ℝ) ^ 2 < 493.677 ^ 2 + 211 ^ 2 ∧ (493.677 ^ 2 + 211 ^ 2 : ℝ) < 537 ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

end

end WikiPhysics.OmegaBaryon
