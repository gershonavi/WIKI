import WikiPhysics.Basic

/-!
# Triple-alpha process (תהליך שלוש האלפא)

* Q-values from atomic masses: 3α → ¹²C gives 7.275 MeV; ⁸Be lies 91.8 keV above 2α.
* The resonance energy 0.3795 MeV above 3α, and its temperature equivalent `Q/k_B`, 4.40·10⁹ K.
* The logarithmic derivative of `−3 ln T − a/T` with respect to `ln T` is `−3 + a/T`; values 41 and 19.
* Energy per kilogram of helium; energies of the two photons.

**Experimental axioms** (values from memory): atomic masses of ⁴He and ⁸Be with bars
±10⁻⁹ u and ±10⁻⁷ u (**ours**, wider than the evaluated ones), and the energy of the Hoyle state,
7.654 ± 0.001 MeV (**our** rounded bar). `Q3a_bar`, `be8_unbound`, `resonance_above_threshold`
derive the statements of the text from them; `hoyle_prediction` shows that Hoyle's 7.68 MeV lies
outside the bar but within 0.03 MeV of every value in it.
Not checked: the Saha equation and the rate formula, and its numerical prefactor.
-/

namespace WikiPhysics.TripleAlpha

noncomputable section

axiom m4 : ℝ
axiom m4_bar : (pm 4.002603254 1e-9).mem m4
axiom m8 : ℝ
axiom m8_bar : (pm 8.0053051 1e-7).mem m8
axiom Ehoyle : ℝ
axiom Ehoyle_bar : (pm 7.654 0.001).mem Ehoyle

/-- MeV per atomic mass unit -/
def uMeV : ℝ := 931.494

theorem Q3a_bar : 7.2745 < (3 * m4 - 12) * uMeV ∧ (3 * m4 - 12) * uMeV < 7.2750 := by
  obtain ⟨a, b⟩ := m4_bar
  norm_num at a b
  unfold uMeV; constructor <;> linarith

/-- ⁸Be is heavier than two alphas, by 91.6–92.1 keV -/
theorem be8_unbound : 0.0916 < (m8 - 2 * m4) * uMeV ∧ (m8 - 2 * m4) * uMeV < 0.0921 := by
  obtain ⟨a, b⟩ := m4_bar
  obtain ⟨c', d⟩ := m8_bar
  norm_num at a b c' d
  unfold uMeV; constructor <;> linarith

/-- the Hoyle state lies above 3α, by 0.378–0.381 MeV -/
theorem resonance_above_threshold : 0.378 < Ehoyle - (3 * m4 - 12) * uMeV ∧
    Ehoyle - (3 * m4 - 12) * uMeV < 0.381 := by
  obtain ⟨a, b⟩ := Ehoyle_bar
  obtain ⟨c', d⟩ := Q3a_bar
  norm_num at a b c' d
  constructor <;> linarith

theorem hoyle_prediction : Ehoyle < 7.68 ∧ 7.68 - Ehoyle < 0.03 := by
  obtain ⟨a, b⟩ := Ehoyle_bar
  norm_num at a b
  constructor <;> linarith

/-- `Q/k_B` in kelvin -/
theorem resonance_temperature : 4.40e9 < 0.3795e6 * e / kB ∧ 0.3795e6 * e / kB < 4.41e9 := by
  unfold e kB; constructor <;> norm_num

/-- `d/ds (−3 s − a e^{−s}) = −3 + a e^{−s}` with `s = ln T`, `e^{−s} = 1/T` -/
theorem exponent (a s : ℝ) :
    HasDerivAt (fun s : ℝ => -3 * s - a * Real.exp (-s)) (-3 + a * Real.exp (-s)) s := by
  have h1 : HasDerivAt (fun s : ℝ => -3 * s) (-3) s := by
    simpa using (hasDerivAt_id' s).const_mul (-3 : ℝ)
  have h2 : HasDerivAt (fun s : ℝ => a * Real.exp (-s)) (a * (Real.exp (-s) * (-1))) s :=
    ((hasDerivAt_id' s).neg.exp).const_mul a
  have h3 := h1.sub h2
  have e1 : -3 + a * Real.exp (-s) = -3 - a * (Real.exp (-s) * (-1)) := by ring
  rw [e1]; exact h3

theorem exponent_values : (-3 : ℝ) + 44.0 / 1 = 41 ∧ (-3 : ℝ) + 44.0 / 2 = 19 := by
  constructor <;> norm_num

theorem photons : (7.654 : ℝ) - 4.439 = 3.215 := by norm_num
theorem energy_per_kg : 5.84e13 < 7.275e6 * e / (12 * 1.66054e-27) ∧
    7.275e6 * e / (12 * 1.66054e-27) < 5.86e13 := by unfold e; constructor <;> norm_num
theorem alpha_density : |(1e8 : ℝ) / (4.0026 * 1.66054e-27) / 1e34 - 1.505| < 0.001 := by
  rw [abs_lt]; constructor <;> norm_num
theorem be8_fraction : |(1.00e-5 : ℝ) * 2.83 * 2.35e-5 - 6.65e-10| < 1e-12 := by
  rw [abs_lt]; constructor <;> norm_num
/-- internal consistency: 7.275 + 0.092 = 7.367, not 7.3367 -/
theorem be8_alpha : (7.275 : ℝ) + 0.092 = 7.367 := by norm_num

end

end WikiPhysics.TripleAlpha
