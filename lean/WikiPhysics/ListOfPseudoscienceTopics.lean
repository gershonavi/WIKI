import WikiPhysics.Basic

/-!
# List of pseudoscience topics — why a "water-fuelled car" cannot work

* Experimental axiom: the standard enthalpy of formation of liquid water,
  −Δ_fH°(H₂O, l, 298.15 K) = 285.830 ± 0.040 kJ/mol (CODATA Key Values for Thermodynamics,
  Cox, Wagman & Medvedev, 1989). Burning hydrogen to liquid water releases this much heat; splitting
  water back into hydrogen and oxygen needs at least this much energy.
* Within: the classical calorimetric value of the NBS tables (Rossini and co-workers),
  68.3174 kcal/mol × 4.184 J/cal = 285.840 kJ/mol.
* Excluded: 241.826 kJ/mol, the enthalpy of formation of water *vapour* (the "lower heating value"
  of hydrogen); it is a different quantity, and confusing the two is a common error in claims about
  water as fuel.
* Electrolysis: the thermoneutral voltage ΔH/(2F) lies between 1.4809 and 1.4815 V; at the
  reversible voltage 1.229 V the electric work 2F × 1.229 V = 237.2 kJ/mol falls short of ΔH by more
  than 48 kJ/mol, which must come in as heat. In every case the energy needed to split the water
  is at least the energy recovered by burning the hydrogen, so no net energy can be drawn from water.
-/

namespace WikiPhysics.ListOfPseudoscienceTopics

/-- −Δ_fH°(H₂O, l) in kJ/mol. -/
axiom dHf : ℝ
axiom codata_key_values : (pm 285.830 0.040).mem dHf

theorem nbs_within_error_bar : (pm 285.830 0.040).mem ((68.3174 : ℝ) * 4.184) := by
  constructor <;> norm_num

theorem vapour_excluded : ¬ (pm 285.830 0.040).mem (241.826 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

/-- Faraday constant (exact since 2019), in C/mol. -/
def faraday : ℝ := 96485.33212

/-- Thermoneutral voltage ΔH/(2F), in volts (ΔH in kJ/mol, hence the factor 1000). -/
noncomputable def thermoneutral : ℝ := dHf * 1000 / (2 * faraday)

theorem thermoneutral_window : (1.4809 : ℝ) < thermoneutral ∧ thermoneutral < 1.4815 := by
  obtain ⟨h1, h2⟩ := codata_key_values
  change (285.830 : ℝ) - 0.040 ≤ dHf at h1
  change dHf ≤ (285.830 : ℝ) + 0.040 at h2
  have hf : (0 : ℝ) < 2 * faraday := by unfold faraday; norm_num
  unfold thermoneutral
  constructor
  · rw [lt_div_iff₀ hf]; unfold faraday; nlinarith
  · rw [div_lt_iff₀ hf]; unfold faraday; nlinarith

/-- At the reversible voltage 1.229 V, the electric work 2F·1.229 V falls short of ΔH by more than
48 kJ/mol. -/
theorem heat_needed_at_reversible_voltage : (48 : ℝ) < dHf - 2 * faraday * 1.229 / 1000 := by
  obtain ⟨h1, _⟩ := codata_key_values
  change (285.830 : ℝ) - 0.040 ≤ dHf at h1
  unfold faraday; nlinarith

/-- No net energy from water: with an electrolyser of efficiency η_e ≤ 1 and an engine of
efficiency η_m ≤ 1, the work returned per unit of electrical work put in, η_e·η_m, is at most 1. -/
theorem no_net_gain (ηe ηm : ℝ) (h1 : 0 ≤ ηe) (h2 : ηe ≤ 1) (h3 : 0 ≤ ηm) (h4 : ηm ≤ 1) :
    ηe * ηm ≤ 1 := by nlinarith

end WikiPhysics.ListOfPseudoscienceTopics
