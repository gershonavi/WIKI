import Mathlib

/-!
# Chronogeometry (Alexandrov–Zeeman)

Facts checked:
* in 1+1 dimensions the causal order is the product order in light-cone
  coordinates u = t - x, v = t + x;
* the causal order is transitive;
* a nonlinear map u ↦ u + 0.6 sin u is strictly increasing, so it preserves the
  1+1 causal order: Alexandrov–Zeeman fails in 1+1 dimensions;
* a boost with β = 0.6 scales u by 2 and v by 1/2, preserving order and the interval;
* a dilation by 2 preserves order but multiplies the interval by 4.

No experimental axiom: these are exact geometric statements.
The Alexandrov–Zeeman theorem itself (dimension ≥ 3) is not formalised here.
-/

namespace WikiPhysics.Chronogeometry

noncomputable section

/-- causal precedence in 1+1 dimensions -/
def precedes (t1 x1 t2 x2 : ℝ) : Prop := |x2 - x1| ≤ t2 - t1

theorem precedes_iff_lightcone (t1 x1 t2 x2 : ℝ) :
    precedes t1 x1 t2 x2 ↔ 0 ≤ (t2 - x2) - (t1 - x1) ∧ 0 ≤ (t2 + x2) - (t1 + x1) := by
  unfold precedes
  rw [abs_le]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

theorem precedes_trans (t1 x1 t2 x2 t3 x3 : ℝ)
    (h12 : precedes t1 x1 t2 x2) (h23 : precedes t2 x2 t3 x3) : precedes t1 x1 t3 x3 := by
  rw [precedes_iff_lightcone] at *
  obtain ⟨a, b⟩ := h12; obtain ⟨c, d⟩ := h23
  constructor <;> linarith

theorem example_q : precedes 0 0 3 1 := by unfold precedes; norm_num [abs_of_pos]

theorem example_r : ¬ precedes 0 0 1 3 := by unfold precedes; norm_num [abs_of_pos]

/-- the nonlinear map has derivative at least 0.4 -/
theorem deriv_lower (u : ℝ) : 0.4 ≤ 1 + 0.6 * Real.cos u := by
  have := Real.neg_one_le_cos u
  linarith

theorem nonlinear_strictMono : StrictMono (fun u : ℝ => u + 0.6 * Real.sin u) := by
  apply strictMono_of_deriv_pos
  intro u
  have hd : deriv (fun u : ℝ => u + 0.6 * Real.sin u) u = 1 + 0.6 * Real.cos u := by
    have : HasDerivAt (fun u : ℝ => u + 0.6 * Real.sin u) (1 + 0.6 * Real.cos u) u :=
      (hasDerivAt_id u).add ((Real.hasDerivAt_sin u).const_mul 0.6)
    exact this.deriv
  rw [hd]
  linarith [deriv_lower u]

/-- the map is not the identity (and, since f(0) = 0 and f(π) = π, not linear): f(π/2) ≠ π/2 -/
theorem nonlinear_not_linear :
    (fun u : ℝ => u + 0.6 * Real.sin u) (Real.pi / 2) ≠ Real.pi / 2 := by
  first | (simp [Real.sin_pi_div_two]; norm_num) | simp [Real.sin_pi_div_two]

/-- boost with β = 0.6, γ = 1.25 in light-cone coordinates -/
theorem boost_lightcone (t x : ℝ) :
    1.25 * (t - 0.6 * x) - 1.25 * (x - 0.6 * t) = 2 * (t - x) ∧
    1.25 * (t - 0.6 * x) + 1.25 * (x - 0.6 * t) = 0.5 * (t + x) := by
  constructor <;> ring

theorem boost_interval (t x : ℝ) :
    (1.25 * (t - 0.6 * x)) ^ 2 - (1.25 * (x - 0.6 * t)) ^ 2 = t ^ 2 - x ^ 2 := by ring

theorem gamma_value : (1.25 : ℝ) = 1 / Real.sqrt (1 - 0.6 ^ 2) := by
  have : Real.sqrt (1 - 0.6 ^ 2) = 0.8 := by
    rw [show (1 - 0.6 ^ 2 : ℝ) = 0.8 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [this]; norm_num

/-- dilation by 2 preserves order but scales the interval by 4 -/
theorem dilation (t1 x1 t2 x2 : ℝ) :
    (precedes t1 x1 t2 x2 ↔ precedes (2 * t1) (2 * x1) (2 * t2) (2 * x2)) ∧
    (2 * t2 - 2 * t1) ^ 2 - (2 * x2 - 2 * x1) ^ 2 = 4 * ((t2 - t1) ^ 2 - (x2 - x1) ^ 2) := by
  refine ⟨?_, by ring⟩
  rw [precedes_iff_lightcone, precedes_iff_lightcone]
  constructor
  · rintro ⟨a, b⟩; constructor <;> linarith
  · rintro ⟨a, b⟩; constructor <;> linarith

end

end WikiPhysics.Chronogeometry
