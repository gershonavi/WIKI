import WikiPhysics.Basic

/-!
# Energy condition — תנאי אנרגיה

Checks of the derivations and worked numbers in the article (units with c = 1 in the fluid algebra):
* `wec_boosted`: for a perfect fluid, `ρ ≥ 0` and `ρ + p ≥ 0` imply `ρ + p v² ≥ 0` for all `0 ≤ v² ≤ 1`
  (the energy density seen by an observer moving with speed v, divided by γ²);
* `wec_boosted_converse`: conversely `ρ + p v² ≥ 0` at v² = 0 and v² = 1 gives the two inequalities;
* `sec_trace`: `T_uu - ½ T g_uu = ρ + ½(-ρ + 3p) = (ρ + 3p)/2`;
* `lambda_fluid`: for `p = -ρ`, ρ > 0: NEC holds with equality and SEC fails;
* `scalar_field`: with `ρ = φ̇²/2 + V`, `p = φ̇²/2 - V`: `ρ + p = φ̇²` and `ρ + 3p = 2φ̇² - 2V`;
* `deceleration_today`: `Ω_m/2 - Ω_Λ = -0.535` for Ω_m = 0.31, Ω_Λ = 0.69 (values quoted from memory);
* `transition_redshift`: `1.644³ < 2·0.69/0.31 < 1.646³`, i.e. acceleration began at z ≈ 0.645;
* `focusing_example`: with `dθ/dτ ≤ -θ²/3` and θ₀ = -3 s⁻¹, the caustic time bound `3/|θ₀|` is 1 s;
* `casimir_energy_1um`: `π² ħ c/(720 d⁴)` at d = 1 µm (d⁴ = 10⁻²⁴ m⁴) lies in (4.33, 4.34)·10⁻⁴ J/m³;
* `casimir_coefficient`: `π² ħ c/240 = π h c/480 ∈ (1.300, 1.301)·10⁻²⁷ N·m²`.

**Experimental axiom (published bar, quoted from memory).** The parallel-plate Casimir coefficient measured
by Bressi, Carugno, Onofrio and Ruoso (2002), `k ∈ [1.04, 1.40]·10⁻²⁷ N·m²` (1.22 ± 0.18).
`casimir_within_error_bar`: the theoretical coefficient lies inside the bar.
-/

namespace WikiPhysics.EnergyCondition

open Real

theorem wec_boosted (ρ p w : ℝ) (h1 : 0 ≤ ρ) (h2 : 0 ≤ ρ + p) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    0 ≤ ρ + p * w := by
  have e : ρ + p * w = (1 - w) * ρ + w * (ρ + p) := by ring
  rw [e]
  have a : 0 ≤ (1 - w) * ρ := mul_nonneg (by linarith) h1
  have b : 0 ≤ w * (ρ + p) := mul_nonneg hw0 h2
  linarith

theorem wec_boosted_converse (ρ p : ℝ) (h : ∀ w : ℝ, 0 ≤ w → w ≤ 1 → 0 ≤ ρ + p * w) :
    0 ≤ ρ ∧ 0 ≤ ρ + p := by
  have a := h 0 le_rfl (by norm_num)
  have b := h 1 (by norm_num) le_rfl
  constructor
  · simpa using a
  · simpa using b

theorem sec_trace (ρ p : ℝ) : ρ + 1 / 2 * (-ρ + 3 * p) = (ρ + 3 * p) / 2 := by ring

theorem lambda_fluid (ρ : ℝ) (h : 0 < ρ) : ρ + -ρ = 0 ∧ ρ + 3 * -ρ < 0 := by
  constructor
  · ring
  · linarith

theorem scalar_field (a V : ℝ) :
    (a ^ 2 / 2 + V) + (a ^ 2 / 2 - V) = a ^ 2 ∧
    (a ^ 2 / 2 + V) + 3 * (a ^ 2 / 2 - V) = 2 * a ^ 2 - 2 * V := by
  constructor <;> ring

theorem deceleration_today : (0.31 : ℝ) / 2 - 0.69 = -0.535 := by norm_num

theorem transition_redshift : (1.644 : ℝ) ^ 3 < 2 * 0.69 / 0.31 ∧ 2 * 0.69 / 0.31 < (1.646 : ℝ) ^ 3 := by
  norm_num

theorem focusing_example : (3 : ℝ) / |(-3 : ℝ)| = 1 := by norm_num

/-- ħ c in J·m -/
noncomputable def hbarc : ℝ := h * c / (2 * π)

theorem casimir_energy_1um : (4.33e-4 : ℝ) < π ^ 2 * hbarc / (720 * 1e-24) ∧
    π ^ 2 * hbarc / (720 * 1e-24) < 4.34e-4 := by
  have hp : π ≠ 0 := Real.pi_pos.ne'
  have e : π ^ 2 * hbarc / (720 * 1e-24) = π * (h * c / 1.44e-21) := by
    unfold hbarc; first | (field_simp; ring) | field_simp | (field_simp; norm_num)
  rw [e]
  have k1 : (1.3794e-4 : ℝ) < h * c / 1.44e-21 := by unfold h c; norm_num
  have k2 : h * c / 1.44e-21 < (1.3795e-4 : ℝ) := by unfold h c; norm_num
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have m1 : (3.1415 : ℝ) * 1.3794e-4 < π * (h * c / 1.44e-21) :=
    mul_lt_mul'' p1 k1 (by norm_num) (by norm_num)
  have m2 : π * (h * c / 1.44e-21) < (3.1416 : ℝ) * 1.3795e-4 :=
    mul_lt_mul'' p2 k2 Real.pi_pos.le (by linarith)
  constructor <;> linarith

/-- theoretical Casimir coefficient π² ħ c / 240 in N·m² -/
noncomputable def kTheory : ℝ := π ^ 2 * hbarc / 240

theorem casimir_coefficient : (1.300e-27 : ℝ) < kTheory ∧ kTheory < 1.301e-27 := by
  have hp : π ≠ 0 := Real.pi_pos.ne'
  have e : kTheory = π * (h * c) / 480 := by
    unfold kTheory hbarc; first | (field_simp; ring) | field_simp
  rw [e]
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  unfold h c
  constructor <;> nlinarith

axiom kExp : ℝ
axiom kExp_bar : (1.04e-27 : ℝ) ≤ kExp ∧ kExp ≤ 1.40e-27

theorem casimir_within_error_bar :
    (1.04e-27 ≤ kTheory ∧ kTheory ≤ 1.40e-27) ∧ |kTheory - kExp| ≤ 0.36e-27 := by
  obtain ⟨a, b⟩ := casimir_coefficient
  obtain ⟨c1, c2⟩ := kExp_bar
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  rw [abs_le]; constructor <;> linarith

end WikiPhysics.EnergyCondition
