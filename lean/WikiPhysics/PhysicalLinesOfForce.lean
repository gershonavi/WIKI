import WikiPhysics.Basic

/-!
# On Physical Lines of Force (על קווי כוח פיזיקליים)

* Weber–Kohlrausch (1856) measured the ratio of electrostatic to electrodynamic units, c_W ≈ 439 450 km/s.
  Divided by √2 (Weber's force law uses c_W = √2·c) it gives Maxwell's 310 740 km/s (1862).
* Fizeau (1849) measured 314 858 km/s (his toothed-wheel method was good to about 5 %, so we take ± 16 000 km/s):
  Maxwell's value and today's c are inside; the raw Weber constant is excluded (off by 40 %).
* Modern check: with μ₀ = 4π·10⁻⁷ and ε₀ = 8.8541878128·10⁻¹², 1/(μ₀ε₀) lies between 2.9979² and 2.998²
  (×10¹⁶), i.e. c = 1/√(μ₀ε₀) ∈ (299 790, 299 800) km/s.
* Magnetic pressure B²/2μ₀ at 1 T: between 397 000 and 398 000 Pa (about 4 atmospheres).
* Displacement current in a charging capacitor: ε₀ (dE/dt) A = I with dE/dt = I/(ε₀A).
-/

namespace WikiPhysics.PhysicalLinesOfForce

theorem weber_over_sqrt2 : 310700 < (439450 : ℝ) / Real.sqrt 2 ∧ (439450 : ℝ) / Real.sqrt 2 < 310780 := by
  have h1 : (1.41421 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 2 < (1.41422 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hp : 0 < Real.sqrt 2 := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

axiom v_fizeau : ℝ
axiom v_fizeau_bar : (pm 314858 16000).mem v_fizeau

theorem maxwell_within_error_bar : (pm 314858 16000).mem 310740 := by
  constructor <;> norm_num

theorem maxwell_vs_fizeau : |(310740 : ℝ) - 314858| < 0.014 * 314858 := by
  rw [abs_lt]; constructor <;> norm_num

theorem modern_c_within_fizeau_bar : (pm 314858 16000).mem 299792.458 := by
  constructor <;> norm_num

theorem weber_constant_excluded : ¬ (pm 314858 16000).mem 439450 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem modern_c :
    (2.9979e8 : ℝ) ^ 2 * (4 * Real.pi * 1e-7 * 8.8541878128e-12) < 1 ∧
    1 < (2.998e8 : ℝ) ^ 2 * (4 * Real.pi * 1e-7 * 8.8541878128e-12) := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  constructor <;> nlinarith

theorem magnetic_pressure : 397000 < (1 : ℝ) / (2 * (4 * Real.pi * 1e-7)) ∧
    (1 : ℝ) / (2 * (4 * Real.pi * 1e-7)) < 398000 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have hp : 0 < 2 * (4 * Real.pi * 1e-7) := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem displacement_current (ε A I : ℝ) (hε : ε ≠ 0) (hA : A ≠ 0) : ε * (I / (ε * A)) * A = I := by
  first | (field_simp; done) | (field_simp; ring)

theorem capacitor_example : (1 : ℝ) / (8.8541878128e-12 * 0.01) > 1.1e13 := by norm_num

end WikiPhysics.PhysicalLinesOfForce
