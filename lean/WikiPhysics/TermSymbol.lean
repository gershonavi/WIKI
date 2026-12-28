import WikiPhysics.Basic

/-!
# Term symbol (סמל איבר)

Exact statements:
* `multiplicity`: the telescoping step `2J+1 = (J+1)² - J²` and the total `(2L+1)(2S+1)`; `count_3D`;
* `count_p3`: C(6,3) = 20 = 4 + 10 + 6, C(6,2) = 15 = 9 + 5 + 1, C(10,2) = 45;
* `s_dot_j`: from `L = J - S`; `g_values`: Landé factors 2, 2/3, 4/3;
* `interval`: the spin-orbit interval between J-1 and J is `A J`.

Experiment (axioms): the levels ³P₁ and ³P₂ of carbon, NIST Handbook: 16.41671 and 43.41350 cm⁻¹.
The bar ±0.0001 cm⁻¹ is **ours**.
* `lande_rule_outside_error_bar`: the ratio of the intervals is not 2 (it lies between 1.64 and 1.65);
* `radio_line`: the ³P₁ - ³P₀ transition lies between 492.15 and 492.17 GHz.

Calcium intervals, the mercury and oxygen lines quoted in the article are from memory and are not used here.
-/

namespace WikiPhysics.TermSymbol

noncomputable section

theorem multiplicity (L S J : ℝ) : 2 * J + 1 = (J + 1) ^ 2 - J ^ 2 ∧
    (L + S + 1) ^ 2 - (L - S) ^ 2 = (2 * S + 1) * (2 * L + 1) := by
  constructor <;> ring

theorem count_3D : (2 * 1 + 1) * (2 * 2 + 1) = 3 + 5 + 7 := by norm_num

theorem count_p3 : Nat.choose 6 3 = 4 + 10 + 6 ∧ Nat.choose 6 2 = 9 + 5 + 1 ∧
    Nat.choose 10 2 = 21 + 9 + 9 + 5 + 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- `l2 = |J-S|² = J² + S² - 2 S·J` -/
theorem s_dot_j (j2 s2 l2 sj : ℝ) (h : l2 = j2 + s2 - 2 * sj) : sj = (j2 + s2 - l2) / 2 := by linarith

def g (L S J : ℝ) : ℝ := 1 + (J * (J + 1) + S * (S + 1) - L * (L + 1)) / (2 * (J * (J + 1)))

theorem g_values : g 0 (1 / 2) (1 / 2) = 2 ∧ g 1 (1 / 2) (1 / 2) = 2 / 3 ∧ g 1 (1 / 2) (3 / 2) = 4 / 3 := by
  unfold g
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

def so (A L S J : ℝ) : ℝ := A / 2 * (J * (J + 1) - L * (L + 1) - S * (S + 1))

theorem interval (A L S J : ℝ) : so A L S J - so A L S (J - 1) = A * J := by unfold so; ring

/-! ## Carbon -/

axiom E1 : ℝ
axiom E1_bar : (pm 16.41671 0.0001).mem E1
axiom E2 : ℝ
axiom E2_bar : (pm 43.41350 0.0001).mem E2

theorem ratio_bounds : 1.64 * E1 < E2 - E1 ∧ E2 - E1 < 1.65 * E1 := by
  have a1 : (16.41671 - 0.0001 : ℝ) ≤ E1 := E1_bar.1
  have a2 : E1 ≤ (16.41671 + 0.0001 : ℝ) := E1_bar.2
  have b1 : (43.41350 - 0.0001 : ℝ) ≤ E2 := E2_bar.1
  have b2 : E2 ≤ (43.41350 + 0.0001 : ℝ) := E2_bar.2
  norm_num at a1 a2 b1 b2
  constructor <;> linarith

theorem lande_rule_outside_error_bar : E2 - E1 < 2 * E1 := by
  have h := ratio_bounds.2
  have a1 : (16.41671 - 0.0001 : ℝ) ≤ E1 := E1_bar.1
  norm_num at a1
  linarith

/-- frequency in GHz: `c` in cm/ns is 29.9792458 -/
theorem radio_line : (492.15 : ℝ) < 29.9792458 * E1 ∧ 29.9792458 * E1 < (492.17 : ℝ) := by
  have a1 : (16.41671 - 0.0001 : ℝ) ≤ E1 := E1_bar.1
  have a2 : E1 ≤ (16.41671 + 0.0001 : ℝ) := E1_bar.2
  norm_num at a1 a2
  constructor <;> linarith

end

end WikiPhysics.TermSymbol
