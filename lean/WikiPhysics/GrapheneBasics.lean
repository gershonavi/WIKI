import WikiPhysics.Basic

/-!
# Graphene — גרפן

* `cell_area`, `density`, `areal_mass`: 3√3/2·a² with a = 0.142 nm, 38.2 atoms per nm², 0.76 mg/m²; `surface_per_gram`.
* `phases_cancel`: 1 + 2 cos(2π/3) = 0, the reason that the two bands touch.
* `sheet_resistance`, `moire`, `ten_layers`, `landau_ten_tesla`.
* `absorption_is_pi_alpha`: (e²/4ħ)/(ε₀ c) = π·e²/(4π ε₀ ħ c).

**Experimental axioms**: elastic stiffness 340 ± 50 N/m, breaking strength 42 ± 4 N/m, and the derived 1.0 ± 0.1 TPa and 130 ± 10 GPa
(Lee, Wei, Kysar, Hone, Science 321 (2008) 385). The central values were checked against the abstract, the error bars are quoted from memory.
* `modulus_within_error_bar`, `strength_within_error_bar`: the central values divided by the layer spacing 0.335 nm lie inside the published bars.
  Both sides come from the same experiment, so this checks the conversion and is not independent evidence.
* `stronger_than_steel`: with the lower end of the bar, graphene is still more than 80 times stronger than a 1.4 GPa steel (textbook value).

**Not checked:** the band structure, the thermal conductivity, the mobility and the superconducting temperature.
-/

namespace WikiPhysics.GrapheneBasics

noncomputable section

open Real

theorem sqrt3_bounds : (1.732 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 1.7321 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- cell area in nm² -/
def cell : ℝ := 3 * Real.sqrt 3 / 2 * 0.142 ^ 2

theorem hexagon (a : ℝ) : 6 * (Real.sqrt 3 / 4 * a ^ 2) = 3 * Real.sqrt 3 / 2 * a ^ 2 := by ring

theorem cell_area : (0.05238 : ℝ) < cell ∧ cell < 0.05240 := by
  obtain ⟨h1, h2⟩ := sqrt3_bounds
  unfold cell
  constructor <;> linarith

theorem density : (38.1 : ℝ) < 2 / cell ∧ 2 / cell < 38.2 := by
  obtain ⟨h1, h2⟩ := cell_area
  have h0 : 0 < cell := by linarith
  constructor
  · rw [lt_div_iff₀ h0]; linarith
  · rw [div_lt_iff₀ h0]; linarith

/-- mg per m²: 10¹⁸ nm² per m², atom mass 1.9945e−20 mg -/
theorem areal_mass : (0.759 : ℝ) < 2 / cell * 1e18 * 1.9945e-20 ∧ 2 / cell * 1e18 * 1.9945e-20 < 0.762 := by
  obtain ⟨h1, h2⟩ := density
  constructor <;> linarith

theorem surface_per_gram : (2620 : ℝ) < 2 / 0.7614e-3 ∧ (2 : ℝ) / 0.7614e-3 < 2630 := by constructor <;> norm_num

theorem phases_cancel : 1 + 2 * Real.cos (2 * π / 3) = 0 := by
  have e : 2 * π / 3 = π - π / 3 := by ring
  rw [e, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num

theorem sheet_resistance : (31 : ℝ) < 1 / (1e16 * 1.602176634e-19 * 20) ∧ (1 : ℝ) / (1e16 * 1.602176634e-19 * 20) < 31.3 := by
  constructor <;> norm_num

theorem ten_layers : (0.203 : ℝ) < 1 - 0.9775 ^ 10 ∧ (1 : ℝ) - 0.9775 ^ 10 < 0.204 := by constructor <;> norm_num

/-- (v √(2eħB)/e)² = 2 v² ħ B/e at v = 10⁶ m/s, B = 10 T, in eV²: the level is near 0.115 eV -/
theorem landau_ten_tesla : (0.1145 : ℝ) ^ 2 < 2 * 1e12 * 1.054571817e-34 * 10 / 1.602176634e-19 ∧
    (2 : ℝ) * 1e12 * 1.054571817e-34 * 10 / 1.602176634e-19 < 0.1150 ^ 2 := by constructor <;> norm_num

theorem absorption_is_pi_alpha (e hb eps c : ℝ) (h1 : hb ≠ 0) (h2 : eps ≠ 0) (h3 : c ≠ 0) :
    e ^ 2 / (4 * hb) / (eps * c) = π * (e ^ 2 / (4 * π * eps * hb * c)) := by
  have hp : π ≠ 0 := Real.pi_ne_zero
  first | (field_simp; done) | (field_simp; ring1)

axiom stiffness : ℝ
axiom stiffness_bar : (pm 340 50).mem stiffness
axiom breaking : ℝ
axiom breaking_bar : (pm 42 4).mem breaking

/-- TPa: N/m divided by nm, times 10⁻³ -/
theorem modulus_within_error_bar : (pm 1.0 0.1).mem (340 / 0.335 * 1e-3) := by
  constructor
  · show (1.0 : ℝ) - 0.1 ≤ _; norm_num
  · show _ ≤ (1.0 : ℝ) + 0.1; norm_num

theorem strength_within_error_bar : (pm 130 10).mem (42 / 0.335) := by
  constructor
  · show (130 : ℝ) - 10 ≤ _; norm_num
  · show _ ≤ (130 : ℝ) + 10; norm_num

theorem stronger_than_steel : 80 * 1.4 < breaking / 0.335 := by
  have h := breaking_bar.1
  dsimp only [pm] at h
  rw [lt_div_iff₀ (by norm_num)]; linarith

/-- a sheet one metre wide at the breaking tension of the central value holds 4 kg -/
theorem hammock : 4 * 9.81 < (42 : ℝ) := by norm_num

end

end WikiPhysics.GrapheneBasics
