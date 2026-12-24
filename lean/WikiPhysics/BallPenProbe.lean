import WikiPhysics.Basic

/-!
# Ball-pen probe — the sheath coefficient α and the electron temperature

Sheath theory for an unmagnetised, ideal Langmuir probe (Maxwellian electrons, Bohm ions with
Tᵢ = Tₑ, no secondary emission): the floating potential sits αTₑ below the plasma potential with
α = ln(jₑ/jᵢ) and jₑ/jᵢ = ½·√(mᵢ/(π mₑ))·e^{1/2}.

* Experimental axiom: on COMPASS and ASDEX Upgrade (deuterium) the electron temperature from a
  ball-pen probe and a Langmuir probe agrees with Thomson scattering when
  Tₑ = (Φ_BPP − V_fl)/2.2 (Adamek et al. 2016). The paper gives no uncertainty on 2.2; the bar
  ± 0.2 is *ours*.
* `ratio_D_large`: for deuterium (mᵢ/mₑ = 3670.48) the ideal ratio exceeds 25.
* `ideal_alpha_excluded`: the ideal unmagnetised value α = ln(jₑ/jᵢ) > 3 is outside the bar, i.e.
  the measured coefficient is **not** derived here; magnetisation and the residual ln R of the
  ball-pen probe lower it. This is an exclusion, not a "within" check.
* `te_example`, `te_range`: Φ_BPP − V_fl = 44 V gives Tₑ = 20 eV, and 18.3–22 eV over the bar.
-/

namespace WikiPhysics.BallPenProbe

def barAlpha : Bar := ⟨2.2 - 0.2, 2.2 + 0.2⟩
axiom alphaEff : ℝ
axiom alphaEff_measured : barAlpha.mem alphaEff

noncomputable def ratioD : ℝ := 1 / 2 * Real.sqrt (3670.48 / Real.pi) * Real.exp (1 / 2)

theorem ratio_D_large : (25 : ℝ) < ratioD := by
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have hs : (34 : ℝ) < Real.sqrt (3670.48 / Real.pi) := by
    rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ hpi0]; nlinarith
  have he : (1.5 : ℝ) ≤ Real.exp (1 / 2) := by
    have := Real.add_one_le_exp (1 / 2 : ℝ); linarith
  unfold ratioD
  nlinarith

theorem exp_three_lt : Real.exp 3 < 21 := by
  have e1 := Real.exp_one_lt_d9
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have up : Real.exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ e1 (by positivity) (by norm_num)
  rw [h3]; have : (2.7182818286 : ℝ) ^ 3 < 21 := by norm_num
  linarith

theorem ideal_alpha_gt_three : (3 : ℝ) < Real.log ratioD := by
  have h := ratio_D_large
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  linarith [exp_three_lt]

theorem ideal_alpha_excluded : ¬ barAlpha.mem (Real.log ratioD) := by
  rintro ⟨-, h⟩
  have := ideal_alpha_gt_three
  norm_num [barAlpha] at h
  linarith

theorem te_example : (44 : ℝ) / 2.2 = 20 := by norm_num

theorem te_range (a : ℝ) (ha : barAlpha.mem a) : 18.3 < 44 / a ∧ 44 / a ≤ 22 := by
  obtain ⟨h1, h2⟩ := ha
  norm_num [barAlpha] at h1 h2
  constructor
  · rw [lt_div_iff₀ (by linarith)]; nlinarith
  · rw [div_le_iff₀ (by linarith)]; nlinarith

end WikiPhysics.BallPenProbe
