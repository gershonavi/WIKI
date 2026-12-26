import WikiPhysics.Basic

/-!
# Zeroth law of thermodynamics (החוק האפס של התרמודינמיקה)

**No experimental axiom.** The zeroth law is a qualitative statement (a property of the
relation "is in thermal equilibrium with"); it has no single measured number that a
theorem could reproduce. What the file checks:

* **Logic.** `ZerothLaw r` says the relation is reflexive and "Euclidean"
  (`a ~ c` and `b ~ c` imply `a ~ b`, Maxwell's form of the law). We prove that it is then
  symmetric and transitive, hence an `Equivalence` (`equivalence`).
* **Empirical temperature.** The quotient map `temp` sends each state to its equivalence
  class; `temp_eq_iff` proves `temp a = temp b ↔ a ~ b`: an empirical temperature exists.
  Conversely `of_thermometer` proves that "equal readings of a thermometer function"
  always satisfies the zeroth law.
* **Counterexample.** `touch_not_zeroth`: the relation "differ by at most 1 degree"
  (what a hand can tell apart) is reflexive and symmetric but violates the zeroth law.
* **Arithmetic of the worked examples** (definitions/conventions, not measurements):
  mixing water (44 °C), the perturbation by a glass thermometer (between 58.4 and
  58.5 °C), the platinum-resistance reading at 50 °C with the IEC 60751
  Callendar–Van Dusen coefficients (between 50.37 and 50.38), and the ideal-gas
  isotherm example.
-/

namespace WikiPhysics.ZerothLaw
open WikiPhysics

/-- Maxwell's form of the zeroth law for a relation `r` ("is in thermal equilibrium with"). -/
structure ZerothLaw {S : Type*} (r : S → S → Prop) : Prop where
  refl : ∀ a, r a a
  eucl : ∀ a b c, r a c → r b c → r a b

variable {S : Type*} {r : S → S → Prop}

theorem ZerothLaw.symm' (z : ZerothLaw r) {a b : S} (h : r a b) : r b a :=
  z.eucl b a b (z.refl b) h

theorem ZerothLaw.trans' (z : ZerothLaw r) {a b c : S} (hab : r a b) (hbc : r b c) : r a c :=
  z.eucl a c b hab (z.symm' hbc)

theorem equivalence (z : ZerothLaw r) : Equivalence r :=
  ⟨z.refl, fun h => z.symm' h, fun h1 h2 => z.trans' h1 h2⟩

/-- The setoid of thermal equilibrium. -/
def eqSetoid (z : ZerothLaw r) : Setoid S := ⟨r, equivalence z⟩

/-- Empirical temperature: the equivalence class (isotherm) of a state. -/
def temp (z : ZerothLaw r) : S → Quotient (eqSetoid z) := fun a => Quotient.mk _ a

theorem temp_eq_iff (z : ZerothLaw r) (a b : S) : temp z a = temp z b ↔ r a b := by
  constructor
  · intro h; exact Quotient.exact h
  · intro h; exact Quotient.sound h

/-- Any thermometer function gives a relation obeying the zeroth law. -/
theorem of_thermometer {α : Type*} (t : S → α) : ZerothLaw (fun a b => t a = t b) :=
  ⟨fun _ => rfl, fun _ _ _ h1 h2 => h1.trans h2.symm⟩

/-- "Feels the same to the hand": temperatures within one degree. -/
def touch (a b : ℝ) : Prop := |a - b| ≤ 1

theorem touch_not_zeroth : ¬ ZerothLaw touch := by
  intro z
  have h := z.eucl 0 2 1 (by unfold touch; norm_num [abs_le]) (by unfold touch; norm_num [abs_le])
  unfold touch at h
  norm_num [abs_le] at h

/-- Mixing 0.2 kg water at 80 °C with 0.3 kg at 20 °C gives 44 °C. -/
theorem mixing_example : ((0.2 : ℝ) * 80 + 0.3 * 20) / (0.2 + 0.3) = 44 := by norm_num

/-- A 10 g glass thermometer (c = 840 J/(kg K), at 20 °C) in 50 g of water at 60 °C. -/
theorem thermometer_perturbation :
    (58.4 : ℝ) < (0.05 * 4186 * 60 + 0.01 * 840 * 20) / (0.05 * 4186 + 0.01 * 840) ∧
    (0.05 * 4186 * 60 + 0.01 * 840 * 20) / (0.05 * 4186 + 0.01 * 840) < (58.5 : ℝ) := by
  constructor <;> norm_num

/-- Platinum thermometer, linear scale fixed at 0 and 100 °C, read at t = 50 °C. -/
noncomputable def ptReading (t : ℝ) : ℝ :=
  100 * (3.9083e-3 * t + (-5.775e-7) * t ^ 2) / (3.9083e-3 * 100 + (-5.775e-7) * 100 ^ 2)

theorem pt_at_50 : (50.37 : ℝ) < ptReading 50 ∧ ptReading 50 < 50.38 := by
  unfold ptReading; constructor <;> norm_num

theorem pt_fixed_points : ptReading 0 = 0 ∧ ptReading 100 = 100 := by
  unfold ptReading; constructor <;> norm_num

/-- Ideal-gas isotherm: sample A (1 mol, 100 kPa, 24.79 L) and sample B (0.5 mol, 200 kPa)
in equilibrium with it must have V_B = n_B θ R / P_B, between 6.19 and 6.21 L. -/
theorem isotherm_example :
    (0.00619 : ℝ) < 0.5 * (100e3 * 0.02479 / 1) / 200e3 ∧
    (0.5 : ℝ) * (100e3 * 0.02479 / 1) / 200e3 < 0.00621 := by
  constructor <;> norm_num

end WikiPhysics.ZerothLaw
