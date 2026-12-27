import WikiPhysics.Basic

/-!
# Ideal solution — תמיסה אידיאלית

* `cryoscopic_within_error_bar`: K_f = R T₀² M / ΔH_fus for water lies within 1.86 ± 0.01 K kg/mol (**our** bar);
* `naphthalene_within_error_bar`: the ideal solubility of naphthalene at 25 °C, from its heat of fusion and melting point only,
  lies within 0.296 ± 0.015 (**our** bar around the solubility measured in benzene);
* `pair_energy`: the mixing energy of the random-pair model is z·x(1−x)[U_AB − (U_AA+U_BB)/2];
* `mixing_deriv`, `ideal_convex`, `regular_unstable`: slope and curvature of the free energy of mixing;
* `vapour_ratio`, `benzene_toluene`, `three_stages`, `arrangements`, `half_mixing_entropy`: the worked numbers.

Heats of fusion and vapour pressures are tabulated values entered as definitions.
**Not checked:** the Stirling limit, the derivation of the chemical potential from phase equilibrium, and non-ideal examples.
-/

namespace WikiPhysics.IdealSolution

open Real

noncomputable section

def Kf : ℝ := 8.314 * 273.15 ^ 2 * 0.018015 / 6010

axiom Kf_meas : ℝ
axiom Kf_bar : 1.85 ≤ Kf_meas ∧ Kf_meas ≤ 1.87

theorem cryoscopic_within_error_bar : 1.85 ≤ Kf ∧ Kf ≤ 1.87 ∧ |Kf - Kf_meas| < 0.02 := by
  have h := Kf_bar
  have h1 : 1.859 < Kf := by unfold Kf; norm_num
  have h2 : Kf < 1.8605 := by unfold Kf; norm_num
  refine ⟨by linarith, by linarith, ?_⟩
  rw [abs_lt]; constructor <;> linarith [h.1, h.2]

/-- −ln x for naphthalene at 298.15 K. -/
def nap : ℝ := 19100 / 8.314 * (1 / 298.15 - 1 / 353.4)

theorem nap_bounds : 1.204 < nap ∧ nap < 1.206 := by
  unfold nap; constructor <;> norm_num

axiom x_meas : ℝ
axiom x_bar : 0.281 ≤ x_meas ∧ x_meas ≤ 0.311

theorem exp_nap_bounds : 0.29 < Real.exp (-nap) ∧ Real.exp (-nap) < 0.31 := by
  have h := nap_bounds
  have e1 := Real.exp_one_gt_d9
  have e2 := Real.exp_one_lt_d9
  have s : Real.exp nap = Real.exp 1 * Real.exp (nap - 1) := by rw [← Real.exp_add]; congr 1; ring
  have a := Real.add_one_le_exp (nap - 1)
  have b := Real.add_one_le_exp (-(nap - 1))
  have p1 := Real.exp_pos (nap - 1)
  have m1 : Real.exp (nap - 1) * Real.exp (-(nap - 1)) = 1 := by rw [← Real.exp_add]; simp
  have up : Real.exp (nap - 1) < 1.26 := by
    by_contra hc
    push_neg at hc
    have q : (0.794 : ℝ) ≤ Real.exp (-(nap - 1)) := by linarith [h.2]
    nlinarith
  have lo : 3.2726 < Real.exp nap := by
    rw [s]
    have : (1.204 : ℝ) ≤ Real.exp (nap - 1) := by linarith [h.1]
    nlinarith
  have hi : Real.exp nap < 3.426 := by
    rw [s]; nlinarith
  have pos := Real.exp_pos nap
  rw [Real.exp_neg, ← one_div]
  constructor
  · rw [lt_div_iff₀ pos]; nlinarith
  · rw [div_lt_iff₀ pos]; nlinarith

theorem naphthalene_within_error_bar :
    0.281 ≤ Real.exp (-nap) ∧ Real.exp (-nap) ≤ 0.311 ∧ |Real.exp (-nap) - x_meas| < 0.03 := by
  have h := exp_nap_bounds
  have m := x_bar
  refine ⟨by linarith [h.1], by linarith [h.2], ?_⟩
  rw [abs_lt]; constructor <;> linarith [h.1, h.2, m.1, m.2]

theorem pair_energy (z x a b c : ℝ) :
    z / 2 * (x ^ 2 * a + (1 - x) ^ 2 * b + 2 * x * (1 - x) * c - x * a - (1 - x) * b)
      = z * x * (1 - x) * (c - (a + b) / 2) := by ring

theorem mixing_deriv (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    HasDerivAt (fun s => s * Real.log s + (1 - s) * Real.log (1 - s)) (Real.log x - Real.log (1 - x)) x := by
  have hx : x ≠ 0 := h0.ne'
  have hy : 1 - x ≠ 0 := by linarith
  have a := (hasDerivAt_id x).mul (Real.hasDerivAt_log hx)
  have c : HasDerivAt (fun s : ℝ => 1 - s) (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
  have b := c.mul (c.log hy)
  refine (a.add b).congr_deriv ?_
  simp only [id]
  first | (field_simp; ring) | field_simp

theorem ideal_convex (x : ℝ) (h0 : 0 < x) (h1 : x < 1) : 1 / x + 1 / (1 - x) = 1 / (x * (1 - x)) ∧ 0 < 1 / (x * (1 - x)) := by
  have hy : 0 < 1 - x := by linarith
  refine ⟨?_, by positivity⟩
  rw [div_add_div _ _ h0.ne' hy.ne']; congr 1; ring

theorem regular_unstable (β : ℝ) (h : 2 < β) : 1 / ((1 / 2 : ℝ) * (1 - 1 / 2)) - 2 * β < 0 := by
  have : 1 / ((1 / 2 : ℝ) * (1 - 1 / 2)) = 4 := by norm_num
  rw [this]; linarith

theorem vapour_ratio (x A B : ℝ) (hB : B ≠ 0) (hx : 1 - x ≠ 0) :
    (x * A) / ((1 - x) * B) = A / B * (x / (1 - x)) := by
  first | (field_simp; ring) | field_simp

theorem benzene_toluene : (0.5 : ℝ) * 95.1 + 0.5 * 28.4 = 61.75 ∧ (0.770 : ℝ) < 0.5 * 95.1 / 61.75 ∧
    0.5 * 95.1 / 61.75 < (0.7701 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem three_stages : (0.973 : ℝ) < (95.1 / 28.4) ^ 3 / (1 + (95.1 / 28.4) ^ 3) ∧
    (95.1 / 28.4) ^ 3 / (1 + (95.1 / 28.4) ^ 3) < (0.9745 : ℝ) := by
  constructor <;> norm_num

theorem arrangements : Nat.choose 4 2 = 6 := by decide

theorem half_mixing_entropy : 5.76 < 8.314 * Real.log 2 ∧ 8.314 * Real.log 2 < 5.77 ∧
    1717 < 298.15 * (8.314 * Real.log 2) ∧ 298.15 * (8.314 * Real.log 2) < 1720 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

end

end WikiPhysics.IdealSolution
