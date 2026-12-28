import Mathlib

/-!
# Homogeneity (physics) — הומוגניות

* `forces_cancel`: if U(x₁+a, x₂+a) = U(x₁, x₂) for all a, written as U(x₁,x₂) = W(x₁ − x₂), the two forces −∂U/∂x₁ and −∂U/∂x₂ add to zero
  (derivatives proved for a differentiable W).
* `energy_rate`: with Newton's law m·v' = −U_x the energy changes only through the explicit time dependence.
* `two_cells`: the hand case of the mixture (variance 1/8). `asphalt`: the worked standard deviation.
* `bounds`: the effective stiffness across layers never exceeds the one along them; `glass_resin`: the numbers 43.4 and 8.1 GPa.
* `free_energy`: the perpetual-motion example. `dipole`: a water molecule in a field gradient. `olbers`: the mean free path of a line of sight.
* `alpha_within_error_bar`: time homogeneity predicts zero drift of the fine-structure constant; PUBLISHED value (axiom, Lange et al. 2021)
  (1.0 ± 1.1)·10⁻¹⁸ per year. `alpha_since_big_bang`: less than 3·10⁻⁸ in 13.8 billion years at a constant rate.
-/

namespace WikiPhysics.HomogeneityBasics

noncomputable section

theorem forces_cancel (W : ℝ → ℝ) (W' x1 x2 : ℝ) (h : HasDerivAt W W' (x1 - x2)) :
    HasDerivAt (fun x => W (x - x2)) W' x1 ∧ HasDerivAt (fun x => W (x1 - x)) (-W') x2 := by
  constructor
  · have g : HasDerivAt (fun x : ℝ => x - x2) 1 x1 := (hasDerivAt_id' x1).sub_const x2
    have k := HasDerivAt.comp x1 h g
    refine k.congr_deriv ?_
    ring
  · have g : HasDerivAt (fun x : ℝ => x1 - x) (-1) x2 := (hasDerivAt_id' x2).const_sub x1
    have k := HasDerivAt.comp x2 h g
    refine k.congr_deriv ?_
    ring

theorem energy_rate (m v a Ux Ut : ℝ) (newton : m * a = -Ux) : m * v * a + Ux * v + Ut = Ut := by
  have h : m * v * a = v * (m * a) := by ring
  rw [h, newton]; ring

theorem two_cells : ((0 - 1 / 2) ^ 2 + (1 / 2 - 1 / 2) ^ 2 + (1 / 2 - 1 / 2) ^ 2 + (1 - 1 / 2) ^ 2 : ℝ) / 4 = 1 / 8 := by norm_num

theorem asphalt : (0.0154 : ℝ) ^ 2 < 0.6 * 0.4 / 1000 ∧ (0.6 : ℝ) * 0.4 / 1000 < 0.0156 ^ 2 ∧ (0.173 : ℝ) ^ 2 < 0.6 * 0.4 / 8 ∧
    (0.6 : ℝ) * 0.4 / 8 < 0.174 ^ 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem bounds (f a b : ℝ) (hf : 0 ≤ f) (hf1 : f ≤ 1) (ha : 0 < a) (hb : 0 < b) :
    1 ≤ (f * a + (1 - f) * b) * (f / a + (1 - f) / b) := by
  have e : (f * a + (1 - f) * b) * (f / a + (1 - f) / b) - 1 = f * (1 - f) * (a - b) ^ 2 / (a * b) := by
    have ha' := ne_of_gt ha
    have hb' := ne_of_gt hb
    field_simp
    ring
  have p : 0 ≤ f * (1 - f) * (a - b) ^ 2 / (a * b) := by
    have h1 : 0 ≤ 1 - f := by linarith
    positivity
  linarith

theorem glass_resin : (0.6 : ℝ) * 70 + 0.4 * 3.5 = 43.4 ∧ (8.1 : ℝ) < 1 / (0.6 / 70 + 0.4 / 3.5) ∧ (1 : ℝ) / (0.6 / 70 + 0.4 / 3.5) < 8.2 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem free_energy : (1 : ℝ) * 9.91 * 10 - 1 * 9.81 * 10 = 1 := by norm_num

/-- water molecule in a field gradient: force in newton, and its ratio to the weight -/
theorem dipole : (6.2e-30 : ℝ) * 5e8 = 3.1e-21 ∧ (1e4 : ℝ) < 3.1e-21 / 2.94e-25 := by constructor <;> norm_num

/-- mean free path in metres for 3.4·10⁻⁵⁹ stars per m³, each of cross-section 1.52·10¹⁸ m² -/
theorem olbers : (1.9e40 : ℝ) < 1 / (3.4e-59 * 1.52e18) ∧ (1 : ℝ) / (3.4e-59 * 1.52e18) < 2.0e40 := by constructor <;> norm_num

/-- fractional drift per year, in units of 10⁻¹⁸ -/
axiom alphaDrift : ℝ
axiom alphaDrift_bar : |alphaDrift - 1.0| ≤ 1.1

theorem alpha_within_error_bar : |(0 : ℝ) - 1.0| ≤ 1.1 := by
  rw [abs_le]; constructor <;> norm_num

theorem alpha_since_big_bang : |alphaDrift * 1e-18 * 1.38e10| < 3e-8 := by
  have h := abs_le.mp alphaDrift_bar
  have h1 : alphaDrift ≤ 2.1 := by linarith [h.2]
  have h2 : -0.1 ≤ alphaDrift := by linarith [h.1]
  rw [abs_lt]
  constructor
  · have : (-3e-8 : ℝ) < -0.1 * (1e-18 * 1.38e10) := by norm_num
    nlinarith [h2]
  · have : (2.1 : ℝ) * (1e-18 * 1.38e10) < 3e-8 := by norm_num
    nlinarith [h1]

end

end WikiPhysics.HomogeneityBasics
