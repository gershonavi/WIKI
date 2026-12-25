import WikiPhysics.Basic

/-!
# Regular thermal regime (משטר תרמי סדיר)

**No experimental axiom**: Kondratiev's limits for a sphere are checked.

* `bi_one`: at `μ = π/2`, `1 − μ cot μ = 1`, so `Bi = 1` gives `μ₁ = π/2`;
* `bi_infinite`: `sin π = 0` (the `Bi → ∞` eigenvalue is `π`);
* `lumped_identity`: `3 (hR/λ) a / R² = h·(4πR²)/(ρc·(4/3)πR³)` with `a = λ/(ρc)`
  (Kondratiev's first theorem = Newton cooling);
* `steel_lumped`: `3·(50·0.02/45)·1.2e-5/0.02² = 0.002`;
* `kondratiev_limit`: `π²·1.2e-5/0.02² ∈ (0.2960, 0.2962)`.
-/

namespace WikiPhysics.RegularThermalRegime

theorem bi_one : 1 - Real.pi / 2 * (Real.cos (Real.pi / 2) / Real.sin (Real.pi / 2)) = 1 := by
  simp

theorem bi_infinite : Real.sin Real.pi = 0 := Real.sin_pi

theorem lumped_identity (h R lam rho c : ℝ) (hR : R ≠ 0) (hl : lam ≠ 0) (hr : rho ≠ 0) (hc : c ≠ 0) :
    3 * (h * R / lam) * (lam / (rho * c)) / R ^ 2 =
      h * (4 * Real.pi * R ^ 2) / (rho * c * (4 / 3 * Real.pi * R ^ 3)) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  first | (field_simp; ring) | field_simp

theorem steel_lumped : (3 : ℝ) * (50 * 0.02 / 45) * 1.2e-5 / 0.02 ^ 2 = 0.002 := by norm_num

theorem kondratiev_limit :
    0.2960 < Real.pi ^ 2 * 1.2e-5 / 0.02 ^ 2 ∧ Real.pi ^ 2 * 1.2e-5 / 0.02 ^ 2 < 0.2962 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have e : Real.pi ^ 2 * 1.2e-5 / 0.02 ^ 2 = Real.pi ^ 2 * 0.03 := by ring
  rw [e]
  constructor <;> nlinarith

end WikiPhysics.RegularThermalRegime
