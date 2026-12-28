import WikiPhysics.Basic

/-!
# Cooper pair — זוג קופר

* `cooper_solution`: with x = e^{2/NV} > 1 the only ε > 0 with (2w + ε)/ε = x is ε = 2w/(x − 1).
* `cooper_condition`: that ε satisfies 1 = (NV/2) ln((2w + ε)/ε); `bound_for_any_attraction`: ε > 0 for every NV > 0.
* `coefficient`: a = C/(2ξ + ε) solves (2ξ + ε) a = C.
* `gap_aluminium`, `pair_breaking_frequency`; `flux_quantum`, `josephson`; `earth_flux`.

**Experimental axiom, published bar:** the first step of the trapped flux in units of h/2e is 1 ± 0.2 (Deaver and Fairbank 1961).
`charge_two_within_error_bar`, `charge_one_excluded`.

**From memory:** T_c = 1.18 K of aluminium. **Not proved here:** BCS theory and the isotope exponent.
-/

namespace WikiPhysics.CooperPairBasics

noncomputable section

/-- first flux step in units of h/(2e) -/
axiom step : ℝ
axiom step_bar : (pm 1 0.2).mem step

theorem coefficient (xi eps C : ℝ) (h : 0 < 2 * xi + eps) : (2 * xi + eps) * (C / (2 * xi + eps)) = C := by
  field_simp

theorem cooper_solution (w x eps : ℝ) (hx : 1 < x) (he : 0 < eps) : (2 * w + eps) / eps = x ↔ eps = 2 * w / (x - 1) := by
  have h1 : 0 < x - 1 := by linarith
  rw [div_eq_iff he.ne', eq_div_iff h1.ne']
  constructor <;> intro h <;> linarith

theorem bound_for_any_attraction (w lam : ℝ) (hw : 0 < w) (hl : 0 < lam) : 0 < 2 * w / (Real.exp (2 / lam) - 1) := by
  have h1 : 1 < Real.exp (2 / lam) := Real.one_lt_exp_iff.mpr (by positivity)
  have h2 : 0 < Real.exp (2 / lam) - 1 := by linarith
  positivity

theorem cooper_condition (w lam : ℝ) (hw : 0 < w) (hl : 0 < lam) :
    lam / 2 * Real.log ((2 * w + 2 * w / (Real.exp (2 / lam) - 1)) / (2 * w / (Real.exp (2 / lam) - 1))) = 1 := by
  have h1 : 1 < Real.exp (2 / lam) := Real.one_lt_exp_iff.mpr (by positivity)
  have h3 := (cooper_solution w (Real.exp (2 / lam)) (2 * w / (Real.exp (2 / lam) - 1)) h1 (bound_for_any_attraction w lam hw hl)).mpr rfl
  rw [h3, Real.log_exp]
  field_simp

/-- meV -/
theorem gap_aluminium : (0.179 : ℝ) < 1.764 * (kB / WikiPhysics.e) * 1.18 * 1000 ∧ 1.764 * (kB / WikiPhysics.e) * 1.18 * 1000 < 0.180 := by
  unfold kB WikiPhysics.e; constructor <;> norm_num

/-- 2 · 0.179 meV / h in Hz -/
theorem pair_breaking_frequency : (86e9 : ℝ) < 2 * 0.000179 * WikiPhysics.e / WikiPhysics.h ∧ 2 * 0.000179 * WikiPhysics.e / WikiPhysics.h < 87e9 := by
  unfold WikiPhysics.h WikiPhysics.e; constructor <;> norm_num

theorem flux_quantum : (2.0678e-15 : ℝ) < WikiPhysics.h / (2 * WikiPhysics.e) ∧ WikiPhysics.h / (2 * WikiPhysics.e) < 2.0679e-15 := by
  unfold WikiPhysics.h WikiPhysics.e; constructor <;> norm_num

/-- Hz per volt -/
theorem josephson : (483.59e12 : ℝ) < 2 * WikiPhysics.e / WikiPhysics.h ∧ 2 * WikiPhysics.e / WikiPhysics.h < 483.60e12 := by
  unfold WikiPhysics.h WikiPhysics.e; constructor <;> norm_num

theorem earth_flux : (1e6 : ℝ) < 3e-5 * (3.14 * 0.005 ^ 2) / 2.0679e-15 := by norm_num

/-- the flux step h/q in units of h/(2e) is 2e/q -/
def predicted (n : ℝ) : ℝ := 2 / n

theorem charge_two_within_error_bar : (pm 1 0.2).mem (predicted 2) := by
  unfold predicted
  constructor
  · show (1 : ℝ) - 0.2 ≤ _; norm_num
  · show _ ≤ (1 : ℝ) + 0.2; norm_num

theorem charge_one_excluded : step < predicted 1 := by
  obtain ⟨a, b⟩ := step_bar
  dsimp only [pm] at b
  unfold predicted
  linarith

end

end WikiPhysics.CooperPairBasics
