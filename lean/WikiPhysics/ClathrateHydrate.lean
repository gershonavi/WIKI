import WikiPhysics.Basic

/-!
# Clathrate hydrate (הידרט קלתרטי)

Exact statements:
* `twelve_pentagons`: a closed cage of pentagons and hexagons with three edges at each vertex has 12 pentagons;
* `water_count`: the numbers of water molecules 46, 136, 34 follow from the cages (each molecule is shared by four);
* `langmuir`: cage occupancy `θ = CP/(1+CP)` lies strictly between 0 and 1 and solves `θ = CP(1-θ)`.

Experiment (one axiom):
* `n_h` with `n_h_bar`: hydration number of methane hydrate, 5.99 ± 0.07 (Circone, Kirby, Stern, J. Phys. Chem. B 109,
  9468, 2005; published bar).
* `full_cages_outside_error_bar`: the ideal value 46/8 = 5.75 is excluded; `occupancy`: between 94 % and 98 % of the
  cages are filled.

Worked numbers: density and gas content, with the lattice constant 1.19 nm (rounded, from memory).
-/

namespace WikiPhysics.ClathrateHydrate

noncomputable section

theorem twelve_pentagons (P H V E : ℚ) (hE : 2 * E = 5 * P + 6 * H) (hV : 3 * V = 5 * P + 6 * H)
    (euler : V - E + (P + H) = 2) : P = 12 := by linarith

theorem water_count : (2 * 20 + 6 * 24) / 4 = 46 ∧ (16 * 20 + 8 * 28) / 4 = 136 ∧ (3 * 20 + 2 * 20 + 1 * 36) / 4 = 34 := by
  norm_num

theorem langmuir (x : ℝ) (hx : 0 < x) : 0 < x / (1 + x) ∧ x / (1 + x) < 1 ∧ x / (1 + x) = x * (1 - x / (1 + x)) := by
  have h : (0 : ℝ) < 1 + x := by linarith
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_lt_one h]; linarith
  · field_simp
    ring

axiom n_h : ℝ
axiom n_h_bar : (pm 5.99 0.07).mem n_h

theorem full_cages_outside_error_bar : (46 / 8 : ℝ) < n_h := by
  have h : (5.99 - 0.07 : ℝ) ≤ n_h := n_h_bar.1
  linarith [show (46 / 8 : ℝ) < 5.99 - 0.07 by norm_num]

theorem occupancy : (0.94 : ℝ) < 5.75 / n_h ∧ 5.75 / n_h < (0.98 : ℝ) := by
  have h1 : (5.99 - 0.07 : ℝ) ≤ n_h := n_h_bar.1
  have h2 : n_h ≤ (5.99 + 0.07 : ℝ) := n_h_bar.2
  have hp : (0 : ℝ) < n_h := by linarith [show (0 : ℝ) < 5.99 - 0.07 by norm_num]
  constructor
  · rw [lt_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; linarith

/-- density in g/cm³ for the measured composition -/
theorem density : (0.93 : ℝ) < (46 * 18.015 + 46 / 5.99 * 16.04) / NA / (1.19e-7) ^ 3 ∧
    (46 * 18.015 + 46 / 5.99 * 16.04) / NA / (1.19e-7) ^ 3 < (0.94 : ℝ) := by
  unfold NA
  constructor <;> norm_num

/-- cubic metres of gas (0 °C, 1 atm) per cubic metre of hydrate -/
theorem gas_content : (169 : ℝ) < 46 / 5.99 / NA / (1.19e-9) ^ 3 * 0.022414 ∧
    46 / 5.99 / NA / (1.19e-9) ^ 3 * 0.022414 < (170 : ℝ) := by
  unfold NA
  constructor <;> norm_num

end

end WikiPhysics.ClathrateHydrate
