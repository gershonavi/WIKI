import WikiPhysics.Basic

/-!
# Born reciprocity (הדדיות בורן)

**No experimental axiom**: Born reciprocity is a structural principle, and its
quantitative offshoots (Caianiello's maximal acceleration) are far beyond any
measured acceleration, so nothing can be compared with a measurement.  The
one measured input is `m_e` (from `Basic`), used to evaluate the electron's
maximal acceleration `2 m_e c³/ħ ∈ (4.6, 4.7)·10²⁹ m/s²`.

Exact checks:
* `(x, p) ↦ (p, −x)` preserves the Poisson bracket (it is canonical), and the
  version without the minus sign reverses it;
* the harmonic-oscillator Hamiltonian is invariant under
  `x ↦ p/(mω)`, `p ↦ −mω x`;
* the transformation applied four times is the identity;
* T-duality: `n²/R² + w²R²/α'²` is invariant under `R ↦ α'/R`, `n ↔ w`.
-/

namespace WikiPhysics.BornReciprocity

open WikiPhysics

/-- Poisson bracket of the new variables for a linear map `X = a x + b p`,
`P = c x + d p` is the determinant `a d − b c`. -/
def bracket (a b c d : ℝ) : ℝ := a * d - b * c

/-- `X = p`, `P = −x`: bracket 1 (canonical). -/
theorem reciprocity_canonical : bracket 0 1 (-1) 0 = 1 := by norm_num [bracket]

/-- Without the minus sign the bracket is −1. -/
theorem swap_not_canonical : bracket 0 1 1 0 = -1 := by norm_num [bracket]

/-- Oscillator invariance. -/
theorem oscillator_invariant (m ω x p : ℝ) (hm : m ≠ 0) (hω : ω ≠ 0) :
    (-(m * ω * x)) ^ 2 / (2 * m) + m * ω ^ 2 * (p / (m * ω)) ^ 2 / 2
      = p ^ 2 / (2 * m) + m * ω ^ 2 * x ^ 2 / 2 := by
  field_simp; ring

/-- Four quarter turns are the identity. -/
theorem four_turns (x p : ℝ) :
    let r : ℝ × ℝ → ℝ × ℝ := fun q => (q.2, -q.1)
    r (r (r (r (x, p)))) = (x, p) := by
  simp

/-- T-duality of the momentum/winding mass terms. -/
theorem t_duality (n w R α : ℝ) (hR : R ≠ 0) (hα : α ≠ 0) :
    w ^ 2 / (α / R) ^ 2 + n ^ 2 * (α / R) ^ 2 / α ^ 2 = n ^ 2 / R ^ 2 + w ^ 2 * R ^ 2 / α ^ 2 := by
  field_simp; ring

def hbar_val : ℝ := 1.054571817e-34

/-- Caianiello's maximal acceleration for the electron, `2 m_e c³/ħ`
(using the rounded `ħ = 1.054571817·10⁻³⁴`). -/
theorem electron_max_accel :
    (4.6e29:ℝ) < 2 * m_e * c ^ 3 / hbar_val ∧ 2 * m_e * c ^ 3 / hbar_val < 4.7e29 := by
  obtain ⟨m1, m2⟩ := m_e_bar
  unfold c hbar_val
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

end WikiPhysics.BornReciprocity
