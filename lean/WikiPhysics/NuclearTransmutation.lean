import WikiPhysics.Basic

/-!
# Nuclear transmutation — התמרה גרעינית

**Experimental axioms (published bars, IAEA Nuclear Data Section table).**
`T_Tc` : half-life of ⁹⁹Tc, (2.111 ± 0.012)·10⁵ years; `T_Cs` : half-life of ¹³⁷Cs, 30.05 ± 0.08 years.

Proved from them, for every value inside the bars:
* `tc_eff_window`: with σφ = 2.3·10⁻⁹ s⁻¹ the effective half-life of ⁹⁹Tc is between 9.5 and 9.6 years
  (stated with ln 2 bounded by Mathlib);
* `cs_gain_small`: the neutron flux raises the ¹³⁷Cs removal rate by between 3.3 % and 3.5 % only.

Exact statements: `chain_counts` (8 α and 6 β⁻ from ²³⁸U to ²⁰⁶Pb), `removal_ode`, `buildup_ode` (the solutions
satisfy their differential equations), `eff_reciprocal`, `two_to_ten`.
Arithmetic: gold from mercury (1473 g), the ALICE mass (29 pg), silicon doping fluence.

The cross sections (23, 0.25, 3080, 0.107 b) are rounded literature values used as inputs without an error bar;
the results that depend on them are therefore illustrations, not tests.
-/

namespace WikiPhysics.NuclearTransmutation

open Real

noncomputable section

axiom T_Tc : ℝ
axiom T_Tc_bar : (pm 2.111e5 0.012e5).mem T_Tc
axiom T_Cs : ℝ
axiom T_Cs_bar : (pm 30.05 0.08).mem T_Cs

/-- Julian year in seconds. -/
def yr : ℝ := 3.15576e7

theorem chain_counts : (238 - 206) / 4 = 8 ∧ 92 - 2 * 8 + 6 = 82 := by decide

theorem removal_ode (N0 k t : ℝ) :
    HasDerivAt (fun s => N0 * Real.exp (-(k * s))) (-k * (N0 * Real.exp (-(k * t)))) t := by
  have l : HasDerivAt (fun s : ℝ => -(k * s)) (-k) t := by
    simpa using ((hasDerivAt_id t).const_mul k).neg
  refine (l.exp.const_mul N0).congr_deriv ?_
  ring

theorem buildup_ode (P k t : ℝ) (hk : k ≠ 0) :
    HasDerivAt (fun s => P / k * (1 - Real.exp (-(k * s))))
      (P - k * (P / k * (1 - Real.exp (-(k * t))))) t := by
  have l : HasDerivAt (fun s : ℝ => -(k * s)) (-k) t := by
    simpa using ((hasDerivAt_id t).const_mul k).neg
  refine ((l.exp.const_sub 1).const_mul (P / k)).congr_deriv ?_
  have h : k * (P / k) = P := by
    first | (field_simp; ring) | field_simp
  calc P / k * -(Real.exp (-(k * t)) * -k) = (k * (P / k)) * Real.exp (-(k * t)) := by ring
    _ = P * Real.exp (-(k * t)) := by rw [h]
    _ = P - (k * (P / k)) * (1 - Real.exp (-(k * t))) := by rw [h]; ring
    _ = P - k * (P / k * (1 - Real.exp (-(k * t)))) := by ring

/-- `1/T_eff = 1/T + σφ/ln 2`. -/
theorem eff_reciprocal (L T s : ℝ) (hL : L ≠ 0) (hT : T ≠ 0) :
    1 / (L / (L / T + s)) = 1 / T + s / L := by
  rw [one_div_div, add_div, div_div, mul_comm T L, ← div_div, div_self hL]

/-- Effective half-life of ⁹⁹Tc (years) for a removal rate 2.3e-9 per second, for every half-life in the bar. -/
def tcEff : ℝ := Real.log 2 / (Real.log 2 / (T_Tc * yr) + 2.3e-9) / yr

theorem tc_natural_rate : 0 < Real.log 2 / (T_Tc * yr) ∧ Real.log 2 / (T_Tc * yr) < 1.1e-13 := by
  obtain ⟨h1, h2⟩ := T_Tc_bar
  have a := Real.log_two_gt_d9
  have b := Real.log_two_lt_d9
  have hy : (0 : ℝ) < T_Tc * yr := by
    have : (0 : ℝ) < T_Tc := by linarith
    unfold yr; positivity
  constructor
  · apply div_pos _ hy; linarith
  · rw [div_lt_iff₀ hy]; unfold yr; linarith

theorem tc_eff_window : 9.5 < tcEff ∧ tcEff < 9.6 := by
  obtain ⟨h1, h2⟩ := tc_natural_rate
  have a := Real.log_two_gt_d9
  have b := Real.log_two_lt_d9
  unfold tcEff
  set q := Real.log 2 / (T_Tc * yr) with hq
  have hs : 0 < q + 2.3e-9 := by linarith
  have hy : (0 : ℝ) < yr := by unfold yr; norm_num
  constructor
  · rw [lt_div_iff₀ hy, lt_div_iff₀ hs]; unfold yr; nlinarith
  · rw [div_lt_iff₀ hy, div_lt_iff₀ hs]; unfold yr; nlinarith

/-- σφ/λ for ¹³⁷Cs at σφ = 2.5e-11 per second. -/
theorem cs_gain_small :
    0.033 < 2.5e-11 / (Real.log 2 / (T_Cs * yr)) ∧ 2.5e-11 / (Real.log 2 / (T_Cs * yr)) < 0.035 := by
  obtain ⟨h1, h2⟩ := T_Cs_bar
  have a := Real.log_two_gt_d9
  have b := Real.log_two_lt_d9
  have hl : (0 : ℝ) < Real.log 2 := by linarith
  have e : 2.5e-11 / (Real.log 2 / (T_Cs * yr)) = 2.5e-11 * (T_Cs * yr) / Real.log 2 := by
    rw [div_div_eq_mul_div]
  rw [e]
  constructor
  · rw [lt_div_iff₀ hl]; unfold yr; linarith
  · rw [div_lt_iff₀ hl]; unfold yr; linarith

theorem two_to_ten : (2 : ℝ) ^ 10 = 1024 := by norm_num

theorem gold_from_mercury :
    1472 < (1e6 : ℝ) / 200.59 * 0.0015 * 197 ∧ (1e6 : ℝ) / 200.59 * 0.0015 * 197 < 1474 := by
  constructor <;> norm_num

theorem gold_time :
    26 < Real.log 2 / (3.08e-21 * 1e14) / 86400 ∧ Real.log 2 / (3.08e-21 * 1e14) / 86400 < 26.1 := by
  have a := Real.log_two_gt_d9
  have b := Real.log_two_lt_d9
  constructor
  · rw [lt_div_iff₀ (by norm_num), lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num), div_lt_iff₀ (by norm_num)]; linarith

theorem alice_mass :
    2.85e-11 < (8.6e10 : ℝ) * 203 / NA ∧ (8.6e10 : ℝ) * 203 / NA < 2.95e-11 := by
  unfold NA; constructor <;> norm_num

theorem silicon_doping :
    1.65e-4 < (5.0e22 : ℝ) * 0.031 * 0.107e-24 ∧ (5.0e22 : ℝ) * 0.031 * 0.107e-24 < 1.67e-4 ∧
    3.0e17 < (5e13 : ℝ) / (5.0e22 * 0.031 * 0.107e-24) ∧
    (5e13 : ℝ) / (5.0e22 * 0.031 * 0.107e-24) < 3.05e17 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

end

end WikiPhysics.NuclearTransmutation
