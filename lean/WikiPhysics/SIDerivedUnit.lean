import WikiPhysics.Basic

/-!
# Derived units (יחידה נגזרת)

A unit is a list of integer exponents of (s, m, kg, A, K, mol, cd); multiplication adds the lists.
The definitions follow the defining formulas (`newton = kg·m/s²`, `volt = watt/ampere`, …), and the theorems check the
base-unit column of the table, `ohm · farad = second`, the pairs of units with equal exponents, and `V²/Ω·s² = J·s`.
Conversions: kWh, km/h, litre-atmosphere. `josephson_hall`: with the exact SI constants `(2e/h)² (h/e²) = 4/h`.

No experimental axiom: every number here is fixed by definition.
* `sound_exponents`, `sound_number`, `electric_field` (V/m = N/C), `surface_tension` (N/m = J/m²); numbers: insulation, lamp, dose, refrigerator, cubic centimetre.
* The years of adoption quoted in the article were compared with NIST SP 330, Appendix 1.
* `motor`, `enzyme_unit`, `faraday`.
-/

namespace WikiPhysics.SIDerivedUnit

/-- exponents of s, m, kg, A, K, mol, cd -/
abbrev U := Fin 7 → ℤ

def one : U := ![0, 0, 0, 0, 0, 0, 0]
def s : U := ![1, 0, 0, 0, 0, 0, 0]
def m : U := ![0, 1, 0, 0, 0, 0, 0]
def kg : U := ![0, 0, 1, 0, 0, 0, 0]
def A : U := ![0, 0, 0, 1, 0, 0, 0]
def mol : U := ![0, 0, 0, 0, 0, 1, 0]
def cd : U := ![0, 0, 0, 0, 0, 0, 1]

def hertz : U := one - s
def radian : U := m - m
def steradian : U := (m + m) - (m + m)
def newton : U := kg + m - s - s
def pascal : U := newton - (m + m)
def joule : U := newton + m
def watt : U := joule - s
def coulomb : U := A + s
def volt : U := watt - A
def farad : U := coulomb - volt
def ohm : U := volt - A
def siemens : U := A - volt
def weber : U := volt + s
def tesla : U := weber - (m + m)
def henry : U := weber - A
def lumen : U := cd + steradian
def lux : U := lumen - (m + m)
def becquerel : U := one - s
def gray : U := joule - kg
def sievert : U := joule - kg
def katal : U := mol - s

theorem table_mechanics : newton = ![-2, 1, 1, 0, 0, 0, 0] ∧ pascal = ![-2, -1, 1, 0, 0, 0, 0] ∧
    joule = ![-2, 2, 1, 0, 0, 0, 0] ∧ watt = ![-3, 2, 1, 0, 0, 0, 0] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem table_electric : volt = ![-3, 2, 1, -1, 0, 0, 0] ∧ farad = ![4, -2, -1, 2, 0, 0, 0] ∧
    ohm = ![-3, 2, 1, -2, 0, 0, 0] ∧ siemens = ![3, -2, -1, 2, 0, 0, 0] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem table_magnetic : weber = ![-2, 2, 1, -1, 0, 0, 0] ∧ tesla = ![-2, 0, 1, -1, 0, 0, 0] ∧
    henry = ![-2, 2, 1, -2, 0, 0, 0] := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem table_rest : lumen = cd ∧ lux = ![0, -2, 0, 0, 0, 0, 1] ∧ gray = ![-2, 2, 0, 0, 0, 0, 0] ∧
    katal = ![-1, 0, 0, 0, 0, 1, 0] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem rc_time : ohm + farad = s := by decide

theorem same_unit : hertz = becquerel ∧ gray = sievert ∧ radian = one ∧ steradian = one := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- `V²/Ω · s² = J·s` -/
theorem planck_unit : (volt + volt) - ohm + (s + s) = joule + s := by decide

noncomputable section

theorem numbers : (1000 * 3600 : ℝ) = 3.6e6 ∧ (72 / 3.6 : ℝ) = 20 ∧ (1 / 2 * 1000 * 20 ^ 2 : ℝ) = 200000 ∧
    (1 / 2 * 1000 * 72 ^ 2 : ℝ) = 2592000 ∧ (1e-3 * 101325 : ℝ) = 101.325 ∧ (1e4 * 100e-6 : ℝ) = 1 := by
  norm_num

theorem josephson_hall : (2 * WikiPhysics.e / WikiPhysics.h) ^ 2 * (WikiPhysics.h / WikiPhysics.e ^ 2)
    = 4 / WikiPhysics.h := by
  unfold WikiPhysics.e WikiPhysics.h; norm_num

theorem josephson_value : (4.8359784e14 : ℝ) < 2 * WikiPhysics.e / WikiPhysics.h ∧
    2 * WikiPhysics.e / WikiPhysics.h < (4.8359785e14 : ℝ) := by
  unfold WikiPhysics.e WikiPhysics.h; constructor <;> norm_num

theorem sound_exponents : pascal - (kg - (m + m + m)) = (m - s) + (m - s) := by decide
theorem electric_field : volt - m = newton - coulomb := by decide
theorem surface_tension : newton - m = joule - (m + m) := by decide
theorem sound_number : (343 : ℝ) ^ 2 < 1.4 * 101325 / 1.20 ∧ (1.4 * 101325 / 1.20 : ℝ) < 344 ^ 2 := by constructor <;> norm_num
theorem insulation : (0.04 * (10 * 20 / 0.1) : ℝ) = 80 := by norm_num
theorem lamp : |(800 / (4 * 3.14159) : ℝ) - 63.7| < 0.1 ∧ |(800 / (4 * 3.14159) / 2 ^ 2 : ℝ) - 15.9| < 0.1 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)
theorem dose : |(5 / 4186 : ℝ) - 0.0012| < 0.00001 := by rw [abs_lt]; constructor <;> norm_num
theorem fridge : |(300 * 3.6e6 / 3.156e7 : ℝ) - 34.2| < 0.1 := by rw [abs_lt]; constructor <;> norm_num
theorem cubic_centimetre : ((1e-2 : ℝ)) ^ 3 = 1e-6 ∧ (1e-3 / 1e-6 : ℝ) = 1000 := by constructor <;> norm_num

theorem motor : |(10 * (2 * 3.14159 * 50) : ℝ) - 3141.6| < 0.1 := by rw [abs_lt]; constructor <;> norm_num
theorem enzyme_unit : |(1e-6 / 60 * 1e9 : ℝ) - 16.7| < 0.1 := by rw [abs_lt]; constructor <;> norm_num
theorem faraday : |(1.602176634e-19 * 6.02214076e23 : ℝ) - 96485.33| < 0.01 := by rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.SIDerivedUnit
