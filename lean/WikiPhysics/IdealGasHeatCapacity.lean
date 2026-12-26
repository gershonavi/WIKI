import WikiPhysics.Basic

/-!
# Heat capacity of an ideal gas (קיבול החום של גז אידאלי)

* **Experimental axioms.**
  * Speed of sound in helium at 20 °C: `v ∈ [997, 1017] m/s`. The central value (about
    1007 m/s) is the commonly quoted figure, recalled from memory; the bar ±10 m/s is **ours**,
    not a published uncertainty.
  * Molar `C_p` of nitrogen at 300 K: `29.12 ± 0.05 J/(mol K)`. The value is the tabulated
    ideal-gas figure (JANAF/NIST, about 29.12–29.13), which is itself derived from spectroscopy;
    the bar is **ours**.
* **Theory and checks.**
  * Joule's law: `T (∂p/∂T)_V - p = 0` for `p = nRT/V` (`joule_law`); for van der Waals the
    same combination is `a n²/V²` (`vdw_internal_pressure`).
  * Mayer: if `dU/dT = n C_V` then `d(U + nRT)/dT = n C_V + n R` (`mayer`); the general
    formula `T V α²/κ_T` with `α = 1/T`, `κ_T = 1/p` gives `nR` (`mayer_general`).
    Air: `R/M ∈ (287.0, 287.1)` J/(kg K); Mayer's ratio `0.287/0.0685 ∈ (4.18, 4.20)` J/cal.
  * Equipartition: `-d/dβ (-(1/2) ln β) = 1/(2β)` (`equipartition`); `γ = 1 + 2/f`
    (`gamma_dof`) and the values 5/3, 7/5, 4/3, 15/13.
  * Einstein function `E(x) = x² eˣ/(eˣ-1)²`: `0 ≤ E(x)`; for N₂ at 300 K (`x = 3374/300`)
    `E < 0.0018`, using `e > 2.718` and `e^(37/150) ≥ 1 + 37/150` to get `eˣ > 74000`.
    Hence the predicted `C_p = R(7/2 + E) ∈ (29.100, 29.116)` and
    `N2_within_error_bar` proves it lies in the nitrogen bar.
  * Helium: `v = √(γRT/M)` with `γ = 5/3` lies in `(1007, 1008)` m/s and in the bar
    (`he_within_error_bar`); `γ = 7/5` (`v < 924`) and Newton's isothermal `γ = 1` (`v < 781`)
    are excluded (`he_diatomic_excluded`, `he_isothermal_excluded`).
* **Not checked.** The CO₂ and N₂ (1000 K, 2000 K) Einstein-function values, the hydrogen
  rotational and ortho/para calculation, and the van der Waals number for nitrogen.
-/

namespace WikiPhysics.IdealGasHeatCapacity
open WikiPhysics

noncomputable section

/-! ## Joule's law and Mayer's relation -/

theorem joule_law (n Rg T V : ℝ) : T * (n * Rg / V) - n * Rg * T / V = 0 := by ring

theorem vdw_internal_pressure (n Rg T V a b : ℝ) :
    T * (n * Rg / (V - n * b)) - (n * Rg * T / (V - n * b) - a * n ^ 2 / V ^ 2) =
      a * n ^ 2 / V ^ 2 := by ring

/-- `H = U + nRT`: its temperature derivative exceeds that of `U` by `nR`. -/
theorem mayer (U : ℝ → ℝ) (n Cv Rg T : ℝ) (hU : HasDerivAt U (n * Cv) T) :
    HasDerivAt (fun x => U x + n * Rg * x) (n * Cv + n * Rg) T := by
  have := hU.add ((hasDerivAt_id' T).const_mul (n * Rg))
  convert this using 1 <;> first | ring | simp

/-- `C_p - C_V = T V α² / κ_T` with `α = 1/T`, `κ_T = 1/p` and `pV = nRT`. -/
theorem mayer_general (n Rg T V p : ℝ) (hT : T ≠ 0) (hp : p ≠ 0) (h : p * V = n * Rg * T) :
    T * V * (1 / T) ^ 2 / (1 / p) = n * Rg := by
  have e : T * V * (1 / T) ^ 2 / (1 / p) = p * V / T := by
    first | (field_simp; ring) | field_simp
  rw [e, h]
  first | field_simp | exact mul_div_cancel_right₀ _ hT

theorem air_R_over_M : (287.0 : ℝ) < R / 0.028965 ∧ R / 0.028965 < 287.1 := by
  unfold R kB NA
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem mayer_joule_per_cal : (4.18 : ℝ) < 0.287 / 0.0685 ∧ (0.287 / 0.0685 : ℝ) < 4.20 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

/-! ## Equipartition -/

/-- `ln z = const - (1/2) ln β`: the derivative of `-(1/2) ln β`. -/
theorem equipartition (b : ℝ) (hb : 0 < b) :
    HasDerivAt (fun x => -(1 / 2 : ℝ) * Real.log x) (-(1 / 2) * b⁻¹) b :=
  (Real.hasDerivAt_log hb.ne').const_mul _

/-- `⟨ε⟩ = -∂ ln z/∂β = 1/(2β) = k_B T / 2`. -/
theorem equipartition_mean (b : ℝ) (hb : 0 < b) : -(-(1 / 2) * b⁻¹) = 1 / (2 * b) := by
  have := hb.ne'
  first | (field_simp; ring) | field_simp | ring

theorem gamma_dof (f Rg : ℝ) (hf : f ≠ 0) (hR : Rg ≠ 0) :
    ((f / 2 + 1) * Rg) / ((f / 2) * Rg) = 1 + 2 / f := by
  first | (field_simp; ring) | field_simp

theorem gamma_values :
    (1 : ℝ) + 2 / 3 = 5 / 3 ∧ (1 : ℝ) + 2 / 5 = 7 / 5 ∧ (1 : ℝ) + 2 / 6 = 4 / 3 ∧
    (1 : ℝ) + 2 / 13 = 15 / 13 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ## Einstein function and nitrogen at 300 K -/

def Evib (x : ℝ) : ℝ := x ^ 2 * Real.exp x / (Real.exp x - 1) ^ 2

theorem Evib_nonneg (x : ℝ) : 0 ≤ Evib x := by
  unfold Evib; positivity

theorem exp_N2_lower : (74000 : ℝ) < Real.exp (3374 / 300) := by
  have hx : (3374 : ℝ) / 300 = 11 + 37 / 150 := by norm_num
  rw [hx, Real.exp_add]
  have e1 : (2.718 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have e11 : Real.exp 11 = Real.exp 1 ^ 11 := by rw [← Real.exp_nat_mul]; norm_num
  have p : (2.718 : ℝ) ^ 11 ≤ Real.exp 1 ^ 11 := pow_le_pow_left₀ (by norm_num) e1.le 11
  have p2 : (59786 : ℝ) < (2.718 : ℝ) ^ 11 := by norm_num
  have hA : (59786 : ℝ) < Real.exp 11 := by rw [e11]; linarith
  have q : (37 / 150 : ℝ) + 1 ≤ Real.exp (37 / 150) := Real.add_one_le_exp _
  have hB : (1.2466 : ℝ) < Real.exp (37 / 150) := by linarith
  have := mul_lt_mul'' hA hB (by norm_num) (by norm_num)
  linarith

theorem Evib_N2_300 : Evib (3374 / 300) < 0.0018 := by
  have hy := exp_N2_lower
  unfold Evib
  set y := Real.exp (3374 / 300) with hydef
  have h1 : 0 < y - 1 := by linarith
  have hpos : 0 < (y - 1) ^ 2 := pow_pos h1 2
  rw [div_lt_iff₀ hpos]
  nlinarith [mul_pos (by linarith : (0 : ℝ) < y - 74000) (by linarith : (0 : ℝ) < y)]

theorem R_bounds : (8.3144 : ℝ) < R ∧ R < 8.3145 := by
  unfold R kB NA; constructor <;> norm_num

/-- Predicted `C_p` of N₂ at 300 K: rigid rotor plus harmonic vibration. -/
def Cp_N2_pred : ℝ := R * (7 / 2 + Evib (3374 / 300))

theorem Cp_N2_pred_bounds : (29.100 : ℝ) < Cp_N2_pred ∧ Cp_N2_pred < 29.116 := by
  obtain ⟨r1, r2⟩ := R_bounds
  have e0 := Evib_nonneg (3374 / 300)
  have e1 := Evib_N2_300
  unfold Cp_N2_pred
  constructor
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ R) e0]
  · have := mul_lt_mul'' r2 (show 7 / 2 + Evib (3374 / 300) < 7 / 2 + 0.0018 by linarith)
      (by linarith) (by linarith)
    linarith

/-- Tabulated `C_p` of N₂ at 300 K, J/(mol K). -/
axiom Cp_N2_meas : ℝ
/-- 29.12 with **our** bar ±0.05. -/
axiom Cp_N2_meas_bar : (pm 29.12 0.05).mem Cp_N2_meas

theorem N2_within_error_bar : (pm 29.12 0.05).mem Cp_N2_pred := by
  obtain ⟨a, b⟩ := Cp_N2_pred_bounds
  show (29.12 : ℝ) - 0.05 ≤ Cp_N2_pred ∧ Cp_N2_pred ≤ 29.12 + 0.05
  constructor <;> linarith

theorem N2_pred_close : |Cp_N2_pred - Cp_N2_meas| ≤ 0.1 := by
  obtain ⟨a, b⟩ := Cp_N2_pred_bounds
  obtain ⟨m1, m2⟩ := Cp_N2_meas_bar
  rw [abs_le]; constructor <;> linarith

/-! ## Speed of sound in helium -/

/-- `v² = γ R T / M` for helium at 293.15 K, `M = 4.0026 g/mol`. -/
def vsq (g : ℝ) : ℝ := g * R * 293.15 / 0.0040026

theorem vsq_53 : (1014100 : ℝ) < vsq (5 / 3) ∧ vsq (5 / 3) < 1016000 := by
  unfold vsq R kB NA
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem vsq_75 : vsq (7 / 5) < 853700 := by
  unfold vsq R kB NA
  rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem vsq_1 : vsq 1 < 609900 := by
  unfold vsq R kB NA
  rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem v_he_bounds : (1007 : ℝ) < Real.sqrt (vsq (5 / 3)) ∧ Real.sqrt (vsq (5 / 3)) < 1008 := by
  obtain ⟨a, b⟩ := vsq_53
  constructor
  · exact Real.lt_sqrt_of_sq_lt (by nlinarith)
  · rw [Real.sqrt_lt' (by norm_num)]; nlinarith

/-- Speed of sound in helium at 20 °C, m/s. -/
axiom v_He : ℝ
/-- About 1007 m/s, with **our** bar ±10 m/s. -/
axiom v_He_bar : (pm 1007 10).mem v_He

theorem he_within_error_bar : (pm 1007 10).mem (Real.sqrt (vsq (5 / 3))) := by
  obtain ⟨a, b⟩ := v_he_bounds
  show (1007 : ℝ) - 10 ≤ Real.sqrt (vsq (5 / 3)) ∧ Real.sqrt (vsq (5 / 3)) ≤ 1007 + 10
  constructor <;> linarith

theorem he_diatomic_excluded : Real.sqrt (vsq (7 / 5)) < v_He := by
  have a := vsq_75
  obtain ⟨m1, m2⟩ := v_He_bar
  have : Real.sqrt (vsq (7 / 5)) < 924 := by
    rw [Real.sqrt_lt' (by norm_num)]; nlinarith
  simp only [pm] at m1
  linarith

theorem he_isothermal_excluded : Real.sqrt (vsq 1) < v_He := by
  have a := vsq_1
  obtain ⟨m1, m2⟩ := v_He_bar
  have : Real.sqrt (vsq 1) < 781 := by
    rw [Real.sqrt_lt' (by norm_num)]; nlinarith
  simp only [pm] at m1
  linarith

end

end WikiPhysics.IdealGasHeatCapacity
