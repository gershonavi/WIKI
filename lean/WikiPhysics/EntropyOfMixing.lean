import WikiPhysics.Basic

/-!
# Entropy of mixing

Checks for the Hebrew article "אנטרופיית ערבוב":

* each ideal component expanding from `V_i = x_i V` to `V` gains `n_i R ln(V/V_i) = -n x_i R ln x_i`;
* one mole of an equimolar binary ideal mixture: `ΔS = R ln 2 ≈ 5.76 J/K`;
* `d/dx [x ln x + (1-x) ln(1-x)] = ln x - ln(1-x)`, which vanishes at `x = 1/2`;
* regular solution: `1/x + 1/(1-x) = 1/(x(1-x)) ≥ 4` on `(0,1)`, so the spinodal condition
  `2χ = 1/(x(1-x))` first has a solution at `χ = 2` (the upper critical solution temperature);
* lattice counting: `C(10,5) = 252 < 2¹⁰`, `C(4,2) = 6`;
* Flory–Huggins reduces to the ideal formula for chain length 1.
-/

namespace WikiPhysics.EntropyOfMixing

open WikiPhysics

/-- Expansion of component `i` from `x V` to `V`. -/
theorem component_expansion (n x Rg V : ℝ) (hx : 0 < x) (hV : 0 < V) :
    n * x * Rg * Real.log (V / (x * V)) = -(n * Rg * (x * Real.log x)) := by
  have : V / (x * V) = x⁻¹ := by rw [mul_comm, ← div_div, div_self hV.ne', one_div]
  rw [this, Real.log_inv]; ring

/-- Equimolar binary mixture, one mole: `-R(½ ln ½ + ½ ln ½) = R ln 2`. -/
theorem equimolar (Rg : ℝ) :
    -(Rg * ((1 / 2) * Real.log (1 / 2) + (1 / 2) * Real.log (1 / 2))) = Rg * Real.log 2 := by
  rw [one_div, Real.log_inv]; ring

theorem equimolar_value : 5.76 < R * Real.log 2 ∧ R * Real.log 2 < 5.77 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have hR : R = 8.31446261815324 := by norm_num [R, kB, NA]
  rw [hR]; constructor <;> nlinarith

/-- Derivative of the (negative) mixing entropy per mole. -/
theorem mix_deriv (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    HasDerivAt (fun y => y * Real.log y + (1 - y) * Real.log (1 - y))
      (Real.log x - Real.log (1 - x)) x := by
  have hx : x ≠ 0 := h0.ne'
  have h1x : 1 - x ≠ 0 := by linarith
  have a := (hasDerivAt_id x).mul (Real.hasDerivAt_log hx)
  have b0 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have b := b0.mul (b0.log h1x)
  have e1 : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
  have e2 : (1 - x) * (-1 / (1 - x)) = -1 := by
    rw [mul_div_assoc', mul_neg_one, neg_div, div_self h1x]
  have key : 1 * Real.log x + id x * x⁻¹ + (-1 * Real.log (1 - x) + (1 - x) * (-1 / (1 - x))) =
      Real.log x - Real.log (1 - x) := by
    simp only [id]; rw [e1, e2]; ring
  exact (a.add b).congr_deriv key

theorem mix_deriv_half : Real.log (1 / 2 : ℝ) - Real.log (1 - 1 / 2) = 0 := by norm_num

/-! ## Regular solutions -/

theorem curvature_identity (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    1 / x + 1 / (1 - x) = 1 / (x * (1 - x)) := by
  have : 1 - x ≠ 0 := by linarith
  rw [div_add_div _ _ h0.ne' this]; ring

/-- `x(1-x) ≤ 1/4`, hence `1/(x(1-x)) ≥ 4`: the spinodal first appears at `χ = 2`. -/
theorem spinodal_min (x : ℝ) (h0 : 0 < x) (h1 : x < 1) : 4 ≤ 1 / (x * (1 - x)) := by
  have hp : 0 < x * (1 - x) := mul_pos h0 (by linarith)
  rw [le_div_iff₀ hp]
  nlinarith [sq_nonneg (x - 1 / 2)]

theorem critical_chi : 2 * (2 : ℝ) = 1 / ((1 / 2) * (1 - 1 / 2)) := by norm_num

/-! ## Lattice counting -/

theorem lattice_small : Nat.choose 4 2 = 6 ∧ Nat.choose 10 5 = 252 ∧ Nat.choose 10 5 < 2 ^ 10 := by
  decide

/-! ## Flory–Huggins -/

/-- Per lattice site: `-(φ/N) ln φ - (1-φ) ln(1-φ)`; for `N = 1` this is the ideal formula. -/
theorem flory_huggins_monomer (φ : ℝ) :
    -(φ / 1 * Real.log φ + (1 - φ) * Real.log (1 - φ)) =
      -(φ * Real.log φ + (1 - φ) * Real.log (1 - φ)) := by
  rw [div_one]

end WikiPhysics.EntropyOfMixing
