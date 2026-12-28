import WikiPhysics.Basic

/-!
# Joule — ג'ול

* Exact SI values (h, the caesium frequency, e) and the exact foot, pound and grain are definitions.
* `joule_1850`: axiom. Joule's 1850 water result, 772.692 ft·lbf per lb·°F, taken as the centre of an interval.
  Joule published no error estimate. The half-width of 1 % is OUR bar.
* `modern_within_error_bar`: the modern 15 °C value, 4185.5 J/(kg K), converted to Joule's units lies inside that 1 % bar.
* The other theorems check the conversions and worked numbers of the article. Everyday values (masses, speeds) are given, not measured here.
-/

namespace WikiPhysics.JouleUnit

noncomputable section

def h0 : ℝ := 6.62607015e-34
def nuCs : ℝ := 9192631770

theorem joule_in_photons : (1.6417e23 : ℝ) < 1 / (h0 * nuCs) ∧ 1 / (h0 * nuCs) < (1.6418e23 : ℝ) := by
  unfold h0 nuCs; constructor <;> norm_num

/-- foot-pound force in joules, and the pound in kilograms -/
def ftlbf : ℝ := 0.3048 * 0.45359237 * 9.80665
def lb : ℝ := 0.45359237

theorem ftlbf_value : (1.35581 : ℝ) < ftlbf ∧ ftlbf < (1.35582 : ℝ) := by
  unfold ftlbf; constructor <;> norm_num

/-- the arithmetic of Joule's water series, from the numbers printed in the paper -/
theorem joule_series : |(403315 / 7000 * (1260.096 / 12) : ℝ) - 6050.186| < 0.01 ∧
    |(97470.2 / 7000 * 0.563209 : ℝ) - 7.842299| < 0.0001 ∧ |(6067.114 / 7.842299 : ℝ) - 773.64| < 0.01 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> norm_num

/-- modern specific heat of water at 15 °C, in ft·lbf per lb per °F -/
def modern : ℝ := 4185.5 * lb * (5 / 9) / ftlbf

axiom jouleValue : ℝ
axiom joule_1850 : |jouleValue - 772.692| ≤ 7.72692

theorem modern_value : (777.9 : ℝ) < modern ∧ modern < (778.0 : ℝ) := by
  unfold modern lb ftlbf; constructor <;> norm_num

theorem modern_within_error_bar : |modern - 772.692| ≤ 7.72692 := by
  have h := modern_value
  rw [abs_le]; constructor <;> linarith [h.1, h.2]

theorem joule_in_SI : |(772.692 * ftlbf / lb * (9 / 5) : ℝ) - 4157| < 1 := by
  unfold ftlbf lb; rw [abs_lt]; constructor <;> norm_num

theorem erg : (1e-3 : ℝ) * 1e-2 * 1e-2 = 1e-7 := by norm_num
theorem kilowatt_hour : (1000 : ℝ) * 3600 = 3.6e6 := by norm_num
theorem newton_metre (v : ℝ) (h : v ^ 2 = 2 * 1 * 1) : 1 / 2 * 1 * v ^ 2 = 1 := by rw [h]; norm_num
theorem electronvolts : (6.24e18 : ℝ) < 1 / 1.602176634e-19 ∧ 1 / 1.602176634e-19 < (6.242e18 : ℝ) := by
  constructor <;> norm_num
theorem battery : (2.5 : ℝ) * 3600 * 1.5 = 13500 := by norm_num
theorem food : |(2000 * 4184 / 86400 : ℝ) - 97| < 0.2 := by rw [abs_lt]; constructor <;> norm_num
theorem car : |(1 / 2 * 1000 * (100 / 3.6) ^ 2 : ℝ) - 386000| < 1000 := by rw [abs_lt]; constructor <;> norm_num
theorem kettle : |(4186 * 80 / 2000 : ℝ) - 167| < 1 := by rw [abs_lt]; constructor <;> norm_num
theorem litre_atmosphere : (101325 : ℝ) * 0.001 = 101.325 := by norm_num
theorem work_of_torque (F r th : ℝ) : F * (r * th) = (r * F) * th := by ring

end

end WikiPhysics.JouleUnit
