import WikiPhysics.Basic

/-!
# Absorption refrigerator — latent heat of water, the ideal COP, and Dalton's law in the fridge

* Experimental axioms: CODATA Key Values for Thermodynamics (Cox, Wagman & Medvedev 1989),
  standard enthalpies of formation at 298.15 K: ΔfH°(H₂O, l) = −285.830 ± 0.040 kJ/mol and
  ΔfH°(H₂O, g) = −241.826 ± 0.040 kJ/mol.
* Within: their difference, the enthalpy of vaporisation of water at 25 °C, lies in
  [43.924, 44.084] kJ/mol (adding the two bars, which is conservative because the two values are
  correlated); per kilogram (M = 18.015 g/mol) this is between 2.438 and 2.448 MJ/kg — the
  cooling obtained from each kilogram of water evaporated in a water–lithium-bromide chiller
  (at 25 °C; the value is larger at lower evaporator temperatures).
* Calculations: the reversible (Carnot) limit of an absorption refrigerator driven at 90 °C,
  rejecting heat at 30 °C and cooling at 5 °C, COP = (1 − T_a/T_g)·T_e/(T_a − T_e), lies in
  [1.83, 1.84], so any claim of COP 2 for these temperatures is excluded; in a fridge at 14 atm
  total pressure with ammonia evaporating at −15 °C (vapour pressure 2.363 bar), hydrogen supplies
  14.1855 − 2.363 = 11.8225 bar.
-/

namespace WikiPhysics.AbsorptionRefrigerator

axiom hLiquid : ℝ
axiom hGas : ℝ
axiom codata_liquid : (pm (-285.830) 0.040).mem hLiquid
axiom codata_gas : (pm (-241.826) 0.040).mem hGas

theorem vaporisation_within_error_bar (l g : ℝ) (hl : (pm (-285.830) 0.040).mem l)
    (hg : (pm (-241.826) 0.040).mem g) : 43.924 ≤ g - l ∧ g - l ≤ 44.084 := by
  unfold pm Bar.mem at hl hg; obtain ⟨h1, h2⟩ := hl; obtain ⟨h3, h4⟩ := hg
  constructor <;> linarith

theorem water_vaporisation : 43.924 ≤ hGas - hLiquid ∧ hGas - hLiquid ≤ 44.084 :=
  vaporisation_within_error_bar hLiquid hGas codata_liquid codata_gas

theorem per_kilogram (d : ℝ) (hd : 43.924 ≤ d ∧ d ≤ 44.084) :
    2.438 ≤ d / 18.015 ∧ d / 18.015 ≤ 2.448 := by
  obtain ⟨h1, h2⟩ := hd
  constructor
  · rw [le_div_iff₀ (by norm_num)]; linarith
  · rw [div_le_iff₀ (by norm_num)]; linarith

/-- The latent heat of 2000 J/g (a round "about 2 MJ/kg") is excluded. -/
theorem two_mj_excluded (d : ℝ) (hd : 43.924 ≤ d ∧ d ≤ 44.084) : ¬ (d / 18.015 ≤ 2.0) := by
  intro h; have := (per_kilogram d hd).1; linarith

noncomputable def copIdeal (tg ta te : ℝ) : ℝ := (1 - ta / tg) * (te / (ta - te))

theorem cop_ideal_value : 1.83 ≤ copIdeal 363.15 303.15 278.15 ∧ copIdeal 363.15 303.15 278.15 ≤ 1.84 := by
  unfold copIdeal; constructor <;> norm_num

theorem cop_two_excluded : copIdeal 363.15 303.15 278.15 < 2 := by
  unfold copIdeal; norm_num

/-- Dalton: 14 atm = 14.1855 bar; hydrogen partial pressure with NH₃ at 2.363 bar. -/
theorem hydrogen_partial_pressure : (14 : ℝ) * 1.01325 - 2.363 = 11.8225 := by norm_num

end WikiPhysics.AbsorptionRefrigerator
