import WikiPhysics.Basic

/-!
# Heat-exchange paradox (פרדוקס חילוף החום)

**No experimental axiom**: a consequence of energy balance and the second law.

Checks:
* `two_trains`: the hand-worked two-portion counterflow example (equal heat
  capacities, pairwise equilibration) ends with cold portions at 75 and 50
  (mean 62.5) and hot portions at 25 and 50 (mean 37.5);
* `counterflow_effectiveness`: from `T_out − T_in = NTU·ΔT` and
  `T_h,in − T_out = ΔT`, the effectiveness is `NTU/(1+NTU)`;
* `counterflow_example`: at `NTU = 4`, `ΔT = 20` and the cold stream exits at 80;
* `parallel_bound`: `(1 − e^{−2n})/2 < 1/2` for every `n`;
* `entropy_generated`: `ln(353.15/273.15) + ln(293.15/373.15) > 0`.
-/

namespace WikiPhysics.HeatExchangeParadox

/-- Pairwise equilibration with equal heat capacities. -/
noncomputable def eq2 (a b : ℝ) : ℝ := (a + b) / 2

theorem two_trains :
    let s1 := eq2 0 100            -- c₁ meets h₁
    let c1 := eq2 s1 100           -- c₁ meets h₂
    let h1 := eq2 0 s1             -- c₂ meets h₁
    let c2 := eq2 h1 c1            -- c₂ meets h₂ (which equals c₁ after step 2)
    c1 = 75 ∧ c2 = 50 ∧ h1 = 25 ∧ (c1 + c2) / 2 = 62.5 ∧ (h1 + c2) / 2 = 37.5 := by
  simp only [eq2]; norm_num

theorem counterflow_effectiveness (Tin Thin Tout dT NTU : ℝ) (hN : 0 ≤ NTU)
    (h1 : Tout - Tin = NTU * dT) (h2 : Thin - Tout = dT) (hne : Thin ≠ Tin) :
    (Tout - Tin) / (Thin - Tin) = NTU / (1 + NTU) := by
  have hsum : Thin - Tin = (1 + NTU) * dT := by linarith
  have hdT : dT ≠ 0 := by
    intro h; apply hne; rw [h] at hsum; linarith
  rw [h1, hsum]
  have : (1 + NTU) ≠ 0 := by linarith
  field_simp

theorem counterflow_example : (100 - 0) / (1 + 4 : ℝ) = 20 ∧ 0 + 4 * (20 : ℝ) = 80 := by
  norm_num

theorem parallel_bound (n : ℝ) : (1 - Real.exp (-2 * n)) / 2 < 1 / 2 := by
  have := Real.exp_pos (-2 * n); linarith

theorem entropy_generated :
    0 < Real.log (353.15 / 273.15) + Real.log (293.15 / 373.15) := by
  rw [← Real.log_mul (by norm_num) (by norm_num)]
  apply Real.log_pos; norm_num

end WikiPhysics.HeatExchangeParadox
