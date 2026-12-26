import WikiPhysics.Basic

/-!
# Beta function (physics) (פונקציית בטא (פיזיקה))

Exact derivations:
* `one_loop_solution`: `α(t) = α₀/(1 − bα₀t)` satisfies `dα/dt = bα²` (t = ln μ/μ₀),
  i.e. `1/α(t) = 1/α₀ − b t`; `inverse_linear`: the reciprocal form;
* `b0_qcd`, `asymptotic_freedom`: `b₀ = 11 − 2n_f/3` is positive exactly for `n_f ≤ 16`
  (for every n_f); `b₀(5) = 23/3`, `b₀(6) = 7`;
* `wilson_fisher`: `β(λ) = −ελ + 3λ²/(16π²)` vanishes at `λ* = 16π²ε/3`;
* `pendleton_ross`: the ratio `R = y_t²/g_s²` is fixed when `(9/2)R − 8 + 7 = 0`, i.e. `R = 2/9`;
* `sm_b_coeffs`: one-loop Standard Model coefficients (GUT-normalised hypercharge, three
  generations, one Higgs doublet): `b₁ = 41/10`, `b₂ = −19/6`, `b₃ = −7`, from
  `b = −(11/3)C_A + (2/3)∑_{Weyl} T(R) + (1/3)∑_{complex scalars} T(R)`.

Numbers:
* `landau_exponent`: `3π/(2α)` with `α = 1/137.036` lies in (645.7, 645.8);
* `alpha_s_at_e2_mZ`: running one loop with `n_f = 5` from `m_Z` to `e²m_Z ≈ 674 GeV`
  (`ln μ/m_Z = 2` exactly), `1/α_s` increases by `2·b₀/(2π) = 23/(3π)`.

Experiment (one axiom):
* `alpha_s_mZ`: the world average `α_s(m_Z) = 0.1180 ± 0.0009` (PDG, published bar, quoted
  from memory). `alpha_s_674_bounds`: the one-loop running then gives
  `α_s(674 GeV) ∈ (0.0909, 0.0923)` — a propagation of the measured input, not a test.
-/

namespace WikiPhysics.BetaFunctionPhysics

noncomputable section

theorem one_loop_solution (b α0 t : ℝ) (h : 1 - b * α0 * t ≠ 0) :
    HasDerivAt (fun s => α0 / (1 - b * α0 * s)) (b * (α0 / (1 - b * α0 * t)) ^ 2) t := by
  have h1 : HasDerivAt (fun s => 1 - b * α0 * s) (-(b * α0)) t := by
    have := ((hasDerivAt_id' t).const_mul (b * α0)).const_sub 1
    simpa using this
  have h2 := (hasDerivAt_const t α0).div h1 h
  convert h2 using 1
  first | (field_simp; ring) | field_simp

theorem inverse_linear (b α0 t : ℝ) (h0 : α0 ≠ 0) (h : 1 - b * α0 * t ≠ 0) :
    1 / (α0 / (1 - b * α0 * t)) = 1 / α0 - b * t := by
  first | (field_simp; ring) | field_simp

def b0 (nf : ℕ) : ℚ := 11 - 2 * (nf : ℚ) / 3

theorem b0_qcd : b0 5 = 23 / 3 ∧ b0 6 = 7 ∧ b0 16 = 1 / 3 ∧ b0 17 = -1 / 3 := by
  unfold b0; norm_num

theorem asymptotic_freedom : ∀ nf : ℕ, (0 < b0 nf ↔ nf ≤ 16) := by
  intro nf
  unfold b0
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    have : (17 : ℚ) ≤ nf := by exact_mod_cast hc
    linarith
  · intro h
    have : (nf : ℚ) ≤ 16 := by exact_mod_cast h
    linarith

theorem wilson_fisher (ε : ℝ) :
    -ε * (16 * Real.pi ^ 2 * ε / 3) + 3 * (16 * Real.pi ^ 2 * ε / 3) ^ 2 / (16 * Real.pi ^ 2) = 0 := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  first | (field_simp; ring) | field_simp

theorem pendleton_ross (R : ℝ) (h : (9 / 2) * R - 8 + 7 = 0) : R = 2 / 9 := by linarith

theorem sm_b_coeffs :
    (2 / 3 : ℚ) * (3 / 5) * (3 * (6 * (1 / 6) ^ 2 + 3 * (2 / 3) ^ 2 + 3 * (1 / 3) ^ 2 + 2 * (1 / 2) ^ 2 + 1 * 1 ^ 2))
      + (1 / 3) * (3 / 5) * (2 * (1 / 2) ^ 2) = 41 / 10 ∧
    -(11 / 3 : ℚ) * 2 + (2 / 3) * (3 * (4 * (1 / 2))) + (1 / 3) * (1 / 2) = -19 / 6 ∧
    -(11 / 3 : ℚ) * 3 + (2 / 3) * (3 * (4 * (1 / 2))) = -7 := by
  norm_num

theorem landau_exponent : (645.7 : ℝ) < 3 * Real.pi / (2 * (1 / 137.036)) ∧
    3 * Real.pi / (2 * (1 / 137.036)) < 645.8 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor <;> norm_num <;> nlinarith

/-- World-average strong coupling at the Z mass. -/
axiom alpha_s_mZ : ℝ
axiom alpha_s_mZ_bar : (0.1171 : ℝ) ≤ alpha_s_mZ ∧ alpha_s_mZ ≤ 0.1189

/-- One loop, n_f = 5, from m_Z to e² m_Z: `1/α = 1/α(m_Z) + 23/(3π)`. -/
def inv_alpha_674 : ℝ := 1 / alpha_s_mZ + 23 / (3 * Real.pi)

theorem alpha_s_674_bounds : (10.84 : ℝ) < inv_alpha_674 ∧ inv_alpha_674 < 10.99 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have ha := alpha_s_mZ_bar
  have hpos : 0 < alpha_s_mZ := by linarith
  have i1 : 1 / alpha_s_mZ ≤ 1 / 0.1171 := one_div_le_one_div_of_le (by norm_num) ha.1
  have i2 : 1 / 0.1189 ≤ 1 / alpha_s_mZ := one_div_le_one_div_of_le hpos ha.2
  have hpi : 0 < 3 * Real.pi := by positivity
  have j1 : 23 / (3 * Real.pi) < 2.441 := by rw [div_lt_iff₀ hpi]; nlinarith
  have j2 : 2.440 < 23 / (3 * Real.pi) := by rw [lt_div_iff₀ hpi]; nlinarith
  unfold inv_alpha_674
  norm_num at i1 i2
  constructor <;> linarith

end

end WikiPhysics.BetaFunctionPhysics
