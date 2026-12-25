import WikiPhysics.Basic

/-!
# Bootstrap model (מודל הבוטסטרפ)

Experimental inputs (PDG masses, GeV, axioms with the PDG bars):
`ρ(770) = 0.77526(23)`, `a₂(1320) = 1.3182(6)`, `ρ₃(1690) = 1.6888(21)`,
`a₄(1970) = 1.967(16)`.

Theory: a linear Regge trajectory `J = α₀ + α′m²` through the J = 1 and
J = 3 states predicts `m²(J=2) = (m_ρ² + m_ρ₃²)/2` and
`m²(J=4) = m_ρ² + (3/2)(m_ρ₃² − m_ρ²)`.  A straight trajectory is itself only
an approximation, so the comparison uses *our* bars (±1 % on m_{a₂},
±3 % on m_{a₄}); the statements are proved for every mass inside the PDG
bars.  The alternative "J linear in m" (not m²) is excluded at ±3 %.
The slope `α′ = 2/(m_ρ₃² − m_ρ²)` is between 0.88 and 0.90 GeV⁻².

Exact algebra for the Veneziano amplitude `Γ(−α(s))Γ(−α(t))/Γ(−α(s)−α(t))`:
crossing symmetry `A(s,t) = A(t,s)` and the residue recursion
`Γ(−a) = (−1−a) Γ(−1−a)`, which makes the residue at `α(s) = 1` equal to
`α(t) + 1`.
-/

namespace WikiPhysics.BootstrapModel

open WikiPhysics

def rho_bar : Bar := pm 0.77526 0.00023
def a2_bar : Bar := pm 1.3182 0.0006
def rho3_bar : Bar := pm 1.6888 0.0021
def a4_bar : Bar := pm 1.967 0.016
axiom mRho : ℝ
axiom mRho_in : rho_bar.mem mRho
axiom mA2 : ℝ
axiom mA2_in : a2_bar.mem mA2
axiom mRho3 : ℝ
axiom mRho3_in : rho3_bar.mem mRho3
axiom mA4 : ℝ
axiom mA4_in : a4_bar.mem mA4

noncomputable def predA2sq : ℝ := (mRho ^ 2 + mRho3 ^ 2) / 2
noncomputable def predA4sq : ℝ := mRho ^ 2 + 3 / 2 * (mRho3 ^ 2 - mRho ^ 2)

lemma sq_bounds : (0.77503:ℝ) ^ 2 ≤ mRho ^ 2 ∧ mRho ^ 2 ≤ (0.77549:ℝ) ^ 2 ∧
    (1.6867:ℝ) ^ 2 ≤ mRho3 ^ 2 ∧ mRho3 ^ 2 ≤ (1.6909:ℝ) ^ 2 := by
  obtain ⟨a1, a2⟩ := mRho_in; obtain ⟨b1, b2⟩ := mRho3_in
  simp only [rho_bar, rho3_bar, pm] at a1 a2 b1 b2
  norm_num at a1 a2 b1 b2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- The J = 2 state predicted by the trajectory matches a₂(1320) within ±1 %. -/
theorem a2_within_error_bar : (0.99 * mA2) ^ 2 ≤ predA2sq ∧ predA2sq ≤ (1.01 * mA2) ^ 2 := by
  obtain ⟨r1, r2, r3, r4⟩ := sq_bounds
  obtain ⟨c1, c2⟩ := mA2_in; simp only [a2_bar, pm] at c1 c2
  unfold predA2sq
  constructor <;> nlinarith

/-- The J = 4 state matches a₄(1970) within ±3 %. -/
theorem a4_within_error_bar : (0.97 * mA4) ^ 2 ≤ predA4sq ∧ predA4sq ≤ (1.03 * mA4) ^ 2 := by
  obtain ⟨r1, r2, r3, r4⟩ := sq_bounds
  obtain ⟨c1, c2⟩ := mA4_in; simp only [a4_bar, pm] at c1 c2
  unfold predA4sq
  constructor <;> nlinarith

/-- "J linear in m" would put the J = 2 state at (m_ρ + m_ρ₃)/2 ≈ 1.23 GeV: excluded at ±3 %. -/
theorem linear_in_mass_excluded : (mRho + mRho3) / 2 < 0.97 * mA2 := by
  obtain ⟨a1, a2⟩ := mRho_in; obtain ⟨b1, b2⟩ := mRho3_in; obtain ⟨c1, c2⟩ := mA2_in
  simp only [rho_bar, rho3_bar, a2_bar, pm] at *
  linarith

/-- Regge slope from ρ and ρ₃. -/
theorem slope_bounds : (0.88:ℝ) < 2 / (mRho3 ^ 2 - mRho ^ 2) ∧ 2 / (mRho3 ^ 2 - mRho ^ 2) < 0.90 := by
  obtain ⟨r1, r2, r3, r4⟩ := sq_bounds
  have hpos : 0 < mRho3 ^ 2 - mRho ^ 2 := by nlinarith
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

/-! ## Veneziano amplitude -/

noncomputable def ven (as at : ℝ) : ℝ :=
  Real.Gamma (-as) * Real.Gamma (-at) / Real.Gamma (-as - at)

/-- Crossing symmetry. -/
theorem crossing (as at : ℝ) : ven as at = ven at as := by
  unfold ven; rw [mul_comm, sub_eq_add_neg, sub_eq_add_neg, add_comm (-at)]

/-- Residue recursion `Γ(−a) = (−1−a) Γ(−1−a)`. -/
theorem gamma_step (a : ℝ) (h : -1 - a ≠ 0) :
    Real.Gamma (-a) = (-1 - a) * Real.Gamma (-1 - a) := by
  have := Real.Gamma_add_one h
  rw [show (-1 - a) + 1 = -a by ring] at this
  exact this

/-- Hence the ratio `Γ(−α_t)/Γ(−1−α_t)` that multiplies the pole at `α(s) = 1`
is `−(α_t + 1)`: the residue is a degree-1 polynomial (spin ≤ 1). -/
theorem residue_one (at : ℝ) (h : -1 - at ≠ 0) (hg : Real.Gamma (-1 - at) ≠ 0) :
    Real.Gamma (-at) / Real.Gamma (-1 - at) = -(at + 1) := by
  rw [gamma_step at h, mul_div_assoc, div_self hg]; ring

end WikiPhysics.BootstrapModel
