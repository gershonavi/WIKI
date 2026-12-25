import WikiPhysics.Basic

/-!
# Bridgman seal (אטם ברידג'מן)

**No experimental axiom**: the seal is a mechanical principle (force balance);
Bridgman's reported pressures have no error bars to compare with a prediction.

Checks:
* `packing_pressure`: force balance `P·A = P_g·(A − a)` gives `P_g = P·A/(A − a)`;
* `packing_exceeds`: for `0 < a < A` and `P > 0`, `P_g > P` (the unsupported-area
  principle);
* `diameter_form`: with `A = πD²/4`, `a = πd²/4`, `A/(A − a) = 1/(1 − (d/D)²)`;
* worked examples: `d/D = 0.4` gives `1/0.84` between 1.190 and 1.191, so 2 GPa
  becomes between 2.380 and 2.381 GPa; `d/D = 0.6` gives `1/0.64 = 1.5625`;
* crust gradient `3000 · 9.81 · 1000 = 2.943 × 10⁷` Pa per km.
-/

namespace WikiPhysics.BridgmanSeal

open WikiPhysics

theorem packing_pressure (P Pg A a : ℝ) (h : A - a ≠ 0) (hb : P * A = Pg * (A - a)) :
    Pg = P * A / (A - a) := by
  rw [hb]; field_simp

theorem packing_exceeds (P A a : ℝ) (hP : 0 < P) (ha : 0 < a) (hA : a < A) :
    P < P * A / (A - a) := by
  have hd : 0 < A - a := by linarith
  rw [lt_div_iff₀ hd]; nlinarith

theorem diameter_form (D d : ℝ) (hD : D ≠ 0) (h : D ^ 2 - d ^ 2 ≠ 0) :
    (Real.pi * D ^ 2 / 4) / (Real.pi * D ^ 2 / 4 - Real.pi * d ^ 2 / 4) = 1 / (1 - (d / D) ^ 2) := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : 1 - (d / D) ^ 2 ≠ 0 := by
    rw [div_pow]; intro h2
    apply h
    field_simp at h2
    linarith
  have h3 : Real.pi * D ^ 2 / 4 - Real.pi * d ^ 2 / 4 ≠ 0 := by
    intro h4; apply h
    have : Real.pi * (D ^ 2 - d ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h5 | h5
    · exact absurd h5 hp
    · exact h5
  rw [div_eq_div_iff h3 h1, div_pow]
  field_simp
  ring

theorem examples : (1.190:ℝ) < 1 / (1 - 0.4 ^ 2) ∧ (1:ℝ) / (1 - 0.4 ^ 2) < 1.191 ∧
    (2.380:ℝ) < 2 / (1 - 0.4 ^ 2) ∧ (2:ℝ) / (1 - 0.4 ^ 2) < 2.381 ∧
    (1:ℝ) / (1 - 0.6 ^ 2) = 1.5625 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem crust_gradient : (3000:ℝ) * 9.81 * 1000 = 2.943e7 := by norm_num

end WikiPhysics.BridgmanSeal
