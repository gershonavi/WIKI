import WikiPhysics.Basic

/-!
# Callan–Symanzik equation (משוואת קאלן–סימנזיק)

**No experimental axiom.** The Callan–Symanzik equation is a structural identity of
renormalized perturbation theory (the bare correlators do not depend on the
renormalization scale `M`); it makes no single numerical prediction by itself. The
article's numbers are evaluations of one-loop running, which is known to be only the
leading approximation. The file checks:
* the one-loop running coupling `ḡ(t) = g/(1 − b g t)` solves `dḡ/dt = b ḡ²`
  (`t = ln(p/M)`), and has a pole (Landau pole) at `t = 1/(b g)`;
* a two-point function `C e^{−2γ s}` (`s = ln M`) solves `(∂/∂s + 2γ) G = 0`: an anomalous
  dimension changes the scaling power;
* asymptotic freedom of QCD: `b₀ = 11 − 2n_f/3 > 0` iff `n_f ≤ 16`;
* Landau pole of `φ⁴` with `λ = 1` (`b = 3/16π²`): `t* = 16π²/3` lies between 52.6 and 52.7;
* `ln(M_Z/m_e)` with `M_Z = 91.1876 GeV`, `m_e = 0.51099895 MeV` lies between 12.09 and 12.1
  (proved from bounds on `e` and `e^{±0.01}`), so the one-loop running of `1/α` with the
  electron alone gives `1/α(M_Z)` between 134.46 and 134.48 — far from the value ≈ 128 that
  includes all charged fermions (stated in the article, not proved here).
-/

namespace WikiPhysics.CallanSymanzik

open Real

/-- One-loop running coupling solves `dḡ/dt = b ḡ²`. -/
theorem running_solution (b g t : ℝ) (hne : 1 - b * g * t ≠ 0) :
    HasDerivAt (fun t : ℝ => g / (1 - b * g * t)) (b * (g / (1 - b * g * t)) ^ 2) t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - b * g * t) (0 - b * g * 1) t :=
    (hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id' t).const_mul (b * g))
  have h2 := (hasDerivAt_const t g).div h1 hne
  convert h2 using 1
  field_simp
  ring

/-- The denominator vanishes at `t = 1/(b g)`: the Landau pole. -/
theorem landau_pole (b g : ℝ) (hb : b ≠ 0) (hg : g ≠ 0) : 1 - b * g * (1 / (b * g)) = 0 := by
  field_simp
  ring

/-- Anomalous scaling: `G(s) = C e^{−2γ s}` satisfies `G' = −2γ G`. -/
theorem anomalous_scaling (C γ s0 : ℝ) :
    HasDerivAt (fun s : ℝ => C * Real.exp (-2 * γ * s)) (-2 * γ * (C * Real.exp (-2 * γ * s0))) s0 := by
  have h1 : HasDerivAt (fun s : ℝ => -2 * γ * s) (-2 * γ * 1) s0 := (hasDerivAt_id' s0).const_mul (-2 * γ)
  have h2 := (h1.exp).const_mul C
  convert h2 using 1
  ring

/-- Asymptotic freedom: `11 − 2 n_f/3 > 0` iff `n_f ≤ 16`. -/
theorem asymptotic_freedom (nf : ℕ) : (0:ℝ) < 11 - 2 * (nf:ℝ) / 3 ↔ nf ≤ 16 := by
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    have : (17:ℝ) ≤ nf := by exact_mod_cast hc
    linarith
  · intro h
    have : (nf:ℝ) ≤ 16 := by exact_mod_cast h
    linarith

/-- Landau pole of `φ⁴` with `λ = 1`: `ln(p*/M) = 16π²/3`. -/
theorem phi4_landau : (52.6:ℝ) < 16 * π ^ 2 / 3 ∧ 16 * π ^ 2 / 3 < 52.7 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor <;> nlinarith

lemma exp_001_upper : Real.exp 0.01 ≤ 1 / 0.99 := by
  have h := Real.add_one_le_exp (-0.01)
  have h2 : Real.exp 0.01 * Real.exp (-0.01) = 1 := by rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos 0.01
  rw [le_div_iff₀ (by norm_num)]
  nlinarith

lemma exp_001_lower : (1.01:ℝ) ≤ Real.exp 0.01 := by
  have := Real.add_one_le_exp 0.01; linarith

lemma exp_1209_upper : Real.exp 12.09 < 178449 := by
  have e1 : Real.exp 12.09 = Real.exp 1 ^ 12 * Real.exp 0.01 ^ 9 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  rw [e1]
  have p1 : Real.exp 1 ^ 12 ≤ (2.7182818286:ℝ) ^ 12 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 12
  have p2 : Real.exp 0.01 ^ 9 ≤ (1 / 0.99:ℝ) ^ 9 :=
    pow_le_pow_left₀ (Real.exp_pos _).le exp_001_upper 9
  calc Real.exp 1 ^ 12 * Real.exp 0.01 ^ 9 ≤ (2.7182818286:ℝ) ^ 12 * (1 / 0.99) ^ 9 :=
        mul_le_mul p1 p2 (by positivity) (by positivity)
    _ < 178449 := by norm_num

lemma exp_121_lower : (178450:ℝ) < Real.exp 12.1 := by
  have e1 : Real.exp 12.1 = Real.exp 1 ^ 12 * Real.exp 0.01 ^ 10 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  rw [e1]
  have p1 : (2.7182818283:ℝ) ^ 12 ≤ Real.exp 1 ^ 12 :=
    pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 12
  have p2 : (1.01:ℝ) ^ 10 ≤ Real.exp 0.01 ^ 10 :=
    pow_le_pow_left₀ (by norm_num) exp_001_lower 10
  calc (178450:ℝ) < (2.7182818283:ℝ) ^ 12 * 1.01 ^ 10 := by norm_num
    _ ≤ Real.exp 1 ^ 12 * Real.exp 0.01 ^ 10 := mul_le_mul p1 p2 (by positivity) (by positivity)

/-- `L = ln(M_Z/m_e)`, both masses in GeV. -/
noncomputable def L : ℝ := Real.log (91.1876 / 0.51099895e-3)

theorem L_bounds : (12.09:ℝ) < L ∧ L < 12.1 := by
  unfold L
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := exp_1209_upper
    have h2 : (178449:ℝ) < 91.1876 / 0.51099895e-3 := by norm_num
    linarith
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have := exp_121_lower
    have h2 : (91.1876 / 0.51099895e-3:ℝ) < 178450 := by norm_num
    linarith

/-- One-loop running with the electron only: `1/α(M_Z) = 1/α(0) − (2/3π) L`. -/
noncomputable def alpha_inv_e : ℝ := 137.035999177 - 2 * L / (3 * π)

theorem alpha_inv_e_bounds : (134.46:ℝ) < alpha_inv_e ∧ alpha_inv_e < 134.48 := by
  unfold alpha_inv_e
  have hL := L_bounds
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp : 0 < 3 * π := by positivity
  constructor
  · have : 2 * L / (3 * π) < 2.5754 := by
      rw [div_lt_iff₀ hp]; nlinarith
    linarith
  · have : 2.5655 < 2 * L / (3 * π) := by
      rw [lt_div_iff₀ hp]; nlinarith
    linarith

end WikiPhysics.CallanSymanzik
