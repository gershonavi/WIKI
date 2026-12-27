import Mathlib

/-!
# Quark–gluon plasma — פלזמת קווארקים-גלואונים

* `dof`: 16 + (7/8)·12·N_f = 37 and 47.5; with photons, e, μ and neutrinos 61.75.
* `freezeout_within_error_bar`: the lattice crossover temperature and the chemical freeze-out temperature
  (two axioms, 156.5 ± 1.5 MeV each, published bars) agree within 3 MeV.
* `bag_model_excluded`: with B^{1/4} = 200 MeV the two-flavour bag model gives T_c between 143.9 and 144.0 MeV
  (stated through the fourth power), outside the lattice bar: the simple model is right only to about 8 %.
* `energy_density_300`: 47.5·π²/30·300⁴/197.327³ is between 16 400 and 16 500 MeV/fm³.
* `debye`: 1.5·4π·0.3 lies between 2.37² and 2.38², so λ_D at 300 MeV is about 0.28 fm.
* `universe_age`: t = 2.42/√61.75/156.5² s lies between 1.25·10⁻⁵ and 1.26·10⁻⁵ s.
* `bjorken`, `compression`, `flow_ratio`, `kss`: the remaining worked numbers.

dE_T/dy = 2000 GeV is a rounded literature value quoted from memory; α_s = 0.3 is illustrative.
-/

namespace WikiPhysics.QuarkGluonPlasmaBasics

noncomputable section

theorem dof :
    (16 : ℝ) + 7 / 8 * (12 * 2) = 37 ∧ (16 : ℝ) + 7 / 8 * (12 * 3) = 47.5 ∧
      (47.5 : ℝ) + 2 + 7 / 8 * 8 + 7 / 8 * 6 = 61.75 := by norm_num

/-- lattice QCD crossover temperature, MeV -/
axiom latticeTc : ℝ
axiom latticeTc_bar : |latticeTc - 156.5| ≤ 1.5
/-- chemical freeze-out temperature from hadron yields at the LHC, MeV -/
axiom freezeoutT : ℝ
axiom freezeoutT_bar : |freezeoutT - 156.5| ≤ 1.5

theorem freezeout_within_error_bar : |latticeTc - freezeoutT| ≤ 3 := by
  have h1 := abs_le.mp latticeTc_bar
  have h2 := abs_le.mp freezeoutT_bar
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- bag model: the critical temperature satisfies B = 34·π²/90·T⁴ -/
theorem bag_model_value (T : ℝ) (hT : 0 < T) (h : 34 * Real.pi ^ 2 / 90 * T ^ 4 = 200 ^ 4) :
    143.8 < T ∧ T < 144.1 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have q1 : (9.8690 : ℝ) < Real.pi ^ 2 := by nlinarith
  have q2 : Real.pi ^ 2 < (9.8697 : ℝ) := by nlinarith
  have hT4 : 0 < T ^ 4 := by positivity
  constructor
  · by_contra hc
    push_neg at hc
    have h4 : T ^ 4 ≤ 143.8 ^ 4 := pow_le_pow_left₀ hT.le hc 4
    have : 34 * Real.pi ^ 2 / 90 * T ^ 4 ≤ 34 * 9.8697 / 90 * 143.8 ^ 4 := by
      apply mul_le_mul _ h4 hT4.le (by positivity)
      linarith
    have h5 : (34 : ℝ) * 9.8697 / 90 * 143.8 ^ 4 < 200 ^ 4 := by norm_num
    linarith
  · by_contra hc
    push_neg at hc
    have h4 : (144.1 : ℝ) ^ 4 ≤ T ^ 4 := pow_le_pow_left₀ (by norm_num) hc 4
    have : 34 * 9.8690 / 90 * (144.1 : ℝ) ^ 4 ≤ 34 * Real.pi ^ 2 / 90 * T ^ 4 := by
      apply mul_le_mul _ h4 (by positivity) (by positivity)
      linarith
    have h5 : (200 : ℝ) ^ 4 < 34 * 9.8690 / 90 * 144.1 ^ 4 := by norm_num
    linarith

theorem bag_model_excluded (T : ℝ) (hT : 0 < T)
    (h : 34 * Real.pi ^ 2 / 90 * T ^ 4 = 200 ^ 4) : 1.5 < |latticeTc - T| := by
  have h1 := abs_le.mp latticeTc_bar
  have h2 := (bag_model_value T hT h).2
  rw [lt_abs]
  left
  linarith [h1.1]

theorem energy_density_300 :
    (16400 : ℝ) < 47.5 * Real.pi ^ 2 / 30 * (300 ^ 4 / 197.327 ^ 3) ∧
      47.5 * Real.pi ^ 2 / 30 * (300 ^ 4 / 197.327 ^ 3) < 16500 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have q1 : (9.8690 : ℝ) < Real.pi ^ 2 := by nlinarith
  have q2 : Real.pi ^ 2 < (9.8697 : ℝ) := by nlinarith
  have r1 : (1054.1 : ℝ) < 300 ^ 4 / 197.327 ^ 3 := by norm_num
  have r2 : (300 : ℝ) ^ 4 / 197.327 ^ 3 < 1054.3 := by norm_num
  constructor <;> nlinarith

theorem debye :
    (2.37 : ℝ) ^ 2 < 1.5 * (4 * Real.pi * 0.3) ∧ 1.5 * (4 * Real.pi * 0.3) < (2.38 : ℝ) ^ 2 ∧
      (0.27 : ℝ) < 197.327 / (2.38 * 300) ∧ 197.327 / (2.37 * 300) < (0.28 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  refine ⟨by nlinarith, by nlinarith, by norm_num, by norm_num⟩

theorem universe_age :
    (1.25e-5 : ℝ) < 2.42 / Real.sqrt 61.75 / 156.5 ^ 2 ∧
      2.42 / Real.sqrt 61.75 / 156.5 ^ 2 < (1.26e-5 : ℝ) := by
  have s1 : (7.858 : ℝ) < Real.sqrt 61.75 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt 61.75 < 7.859 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs : (0 : ℝ) < Real.sqrt 61.75 := by linarith
  have i1 : (0.3079 : ℝ) < 2.42 / Real.sqrt 61.75 := by
    rw [lt_div_iff₀ hs]; nlinarith
  have i2 : 2.42 / Real.sqrt 61.75 < (0.3080 : ℝ) := by
    rw [div_lt_iff₀ hs]; nlinarith
  constructor
  · rw [lt_div_iff₀ (by norm_num)]
    calc (1.25e-5 : ℝ) * 156.5 ^ 2 < 0.3079 := by norm_num
      _ < _ := i1
  · rw [div_lt_iff₀ (by norm_num)]
    calc 2.42 / Real.sqrt 61.75 < (0.3080 : ℝ) := i2
      _ < 1.26e-5 * 156.5 ^ 2 := by norm_num

theorem bjorken : (14 : ℝ) < 2000 / 138 ∧ (2000 : ℝ) / 138 < 15 := by norm_num

theorem compression : (1 : ℝ) / 0.16 = 6.25 ∧ (2.5 : ℝ) < 6.25 / 2.48 := by norm_num

theorem flow_ratio : ((1 : ℝ) + 2 * 0.1) / (1 - 2 * 0.1) = 1.5 := by norm_num

theorem kss : (0.0795 : ℝ) < 1 / (4 * Real.pi) ∧ 1 / (4 * Real.pi) < 0.0796 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have p0 := Real.pi_pos
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

end

end WikiPhysics.QuarkGluonPlasmaBasics
