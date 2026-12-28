import Mathlib

/-!
# Transition metals — מתכות מעבר

* `crystal_field`: 2E_e + 3E_t = 0 and E_e − E_t = Δ give E_e = 3Δ/5, E_t = −2Δ/5.
* `low_spin_iff`: for d⁶ the low-spin state is lower exactly when Δ > P; `water_high_spin`, `cyanide_low_spin`.
* `spin_only`: 4·(n/2)(n/2 + 1) = n(n + 2); `spin_only_values`: the squares in the table.
* `exchange_pairs`: 6 pairs for four and 10 for five parallel electrons.
* `permanganate`: charge and atom balance; `titration`: 0.140 g of iron.
* `iron_within_error_bar`: μ₀·n·2.22 μ_B agrees with the measured saturation of iron (axiom: 2.16 ± 0.03 T, OUR bar) within 0.08 T.
* `titanium`, `electroplating`: the remaining numbers. Ligand-field data are rounded literature values.
-/

namespace WikiPhysics.TransitionMetalBasics

noncomputable section

theorem crystal_field (Ee Et D : ℝ) (h1 : 2 * Ee + 3 * Et = 0) (h2 : Ee - Et = D) : Ee = 3 / 5 * D ∧ Et = -(2 / 5) * D := by
  constructor <;> linarith

def highSpin (D P : ℝ) : ℝ := 4 * (-(2 / 5) * D) + 2 * (3 / 5 * D) + 1 * P
def lowSpin (D P : ℝ) : ℝ := 6 * (-(2 / 5) * D) + 3 * P

theorem low_spin_iff (D P : ℝ) : lowSpin D P < highSpin D P ↔ P < D := by
  unfold lowSpin highSpin
  constructor <;> intro h <;> linarith

theorem water_high_spin : highSpin 10400 17600 < lowSpin 10400 17600 := by unfold highSpin lowSpin; norm_num
theorem cyanide_low_spin : lowSpin 32800 17600 < highSpin 32800 17600 := by unfold highSpin lowSpin; norm_num

theorem spin_only (n : ℝ) : 2 ^ 2 * (n / 2 * (n / 2 + 1)) = n * (n + 2) := by ring

theorem spin_only_values : (1.73 : ℝ) ^ 2 < 1 * (1 + 2) ∧ (1 : ℝ) * (1 + 2) < 1.74 ^ 2 ∧ (4.89 : ℝ) ^ 2 < 4 * (4 + 2) ∧
    (4 : ℝ) * (4 + 2) < 4.90 ^ 2 ∧ (5.91 : ℝ) ^ 2 < 5 * (5 + 2) ∧ (5 : ℝ) * (5 + 2) < 5.92 ^ 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem exchange_pairs : Nat.choose 4 2 = 6 ∧ Nat.choose 5 2 = 10 := by decide

theorem permanganate : (-1 : ℤ) + 8 + 5 * 2 = 2 + 5 * 3 ∧ (7 : ℤ) - 2 = 5 * (3 - 2) ∧ 4 = 4 * 1 ∧ 8 = 4 * 2 := by norm_num

theorem titration : (0.139 : ℝ) < 0.0250 * 0.0200 * 5 * 55.85 ∧ (0.0250 : ℝ) * 0.0200 * 5 * 55.85 < 0.140 := by
  constructor <;> norm_num

def ironField : ℝ := 4 * Real.pi * 1e-7 * (7.874e6 / 55.845 * 6.02214076e23 * 2.22 * 9.274e-24)

/-- saturation of iron at room temperature, tesla -/
axiom ironSaturation : ℝ
axiom ironSaturation_bar : |ironSaturation - 2.16| ≤ 0.03

theorem iron_within_error_bar : |ironField - ironSaturation| ≤ 0.08 := by
  have h := abs_le.mp ironSaturation_bar
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have c1 : (1748100 : ℝ) < 7.874e6 / 55.845 * 6.02214076e23 * 2.22 * 9.274e-24 := by norm_num
  have c2 : (7.874e6 / 55.845 * 6.02214076e23 * 2.22 * 9.274e-24 : ℝ) < 1748200 := by norm_num
  have h1 : (2.19 : ℝ) < ironField := by unfold ironField; nlinarith
  have h2 : ironField < (2.20 : ℝ) := by unfold ironField; nlinarith
  rw [abs_le]; constructor <;> linarith [h.1, h.2]

theorem titanium : (2.51 : ℝ) < 1239.84 / 493 ∧ (1239.84 : ℝ) / 493 < 2.52 := by constructor <;> norm_num

theorem electroplating : (2.37 : ℝ) < 2 * 3600 / (2 * 96485) * 63.55 ∧ (2 : ℝ) * 3600 / (2 * 96485) * 63.55 < 2.38 := by
  constructor <;> norm_num

end

end WikiPhysics.TransitionMetalBasics
