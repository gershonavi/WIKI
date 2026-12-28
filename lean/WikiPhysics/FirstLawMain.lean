import WikiPhysics.Basic

/-!
# First law of thermodynamics — החוק הראשון של התרמודינמיקה

* `three_paths`: the three paths between the same two states of the monatomic gas (Q and W differ, ΔU = 4500 J), and `cycle`.
* `cp_minus_cv`, `adiabat`: C_P = C_V + nR; ln T + (γ−1) ln V is constant when C dT = −P dV.
* `isothermal_work`: d/dV (nRT ln V) = nRT/V. `micro_split`: d(Σ nᵢEᵢ) splits into Σ Eᵢ dnᵢ + Σ nᵢ dEᵢ (two levels).
* `hess_example`, `joule_drop`, `waterfall`, `kettle`, `nozzle`, `boiling`, `battery`, `heat_pump`: the numbers.

**Experimental axiom, with a bar of ours:** the mechanical equivalent of heat from Joule's five series of 1850 (ft·lbf/Btu: 772.692, 772.814, 775.352,
776.045, 773.930; table quoted in the commentary PMC4360093). Joule gave no error estimate; the bar is **the full range of his five values**.
`modern_outside_error_bar`: today's 778.0 lies outside this range, so there was a systematic error; `modern_within_one_percent`: it is
less than 1 % away from every value of the range.
-/

namespace WikiPhysics.FirstLawMain

noncomputable section

/-- internal energy of the monatomic ideal gas, P in kPa and V in litres give joules -/
def U (P V : ℝ) : ℝ := 3 / 2 * P * V

theorem three_paths : U 200 20 - U 100 10 = 4500 ∧
    (4500 : ℝ) + 200 * 10 = 6500 ∧ (4500 : ℝ) + (100 + 200) / 2 * 10 = 6000 ∧ (4500 : ℝ) + 100 * 10 = 5500 := by
  unfold U; norm_num

theorem cycle : (6500 : ℝ) - 5500 = 2000 - 1000 := by norm_num

/-- at constant pressure P dV/dT = nR, so dU/dT + P dV/dT = C_V + nR -/
theorem cp_minus_cv (Cv n R' P : ℝ) (hP : P ≠ 0) (T : ℝ) :
    HasDerivAt (fun t => Cv * t + P * (n * R' * t / P)) (Cv + n * R') T := by
  have h1 : HasDerivAt (fun t : ℝ => (Cv + n * R') * t) (Cv + n * R') T := by
    simpa using (hasDerivAt_id' T).const_mul (Cv + n * R')
  convert h1 using 1
  funext t
  field_simp

theorem adiabat (T V : ℝ → ℝ) (T' V' g t : ℝ) (hT : 0 < T t) (hV : 0 < V t) (h1 : HasDerivAt T T' t) (h2 : HasDerivAt V V' t)
    (h : T' = -(g - 1) * T t * V' / V t) : HasDerivAt (fun s => Real.log (T s) + (g - 1) * Real.log (V s)) 0 t := by
  have h3 := (h1.log hT.ne').add ((h2.log hV.ne').const_mul (g - 1))
  convert h3 using 1
  have a := hT.ne'
  have b := hV.ne'
  rw [h]
  first | (field_simp; done) | (field_simp; ring1)

theorem isothermal_work (nRT V : ℝ) (hV : V ≠ 0) : HasDerivAt (fun v => nRT * Real.log v) (nRT / V) V := by
  have h := (Real.hasDerivAt_log hV).const_mul nRT
  convert h using 1

theorem isothermal_doubling : (1728 : ℝ) < R * 300 * Real.log 2 ∧ R * 300 * Real.log 2 < (1730 : ℝ) := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  unfold R kB NA
  constructor <;> nlinarith

theorem micro_split (n1 n2 E1 E2 : ℝ → ℝ) (a b c' d t : ℝ) (h1 : HasDerivAt n1 a t) (h2 : HasDerivAt n2 b t)
    (h3 : HasDerivAt E1 c' t) (h4 : HasDerivAt E2 d t) :
    HasDerivAt (fun s => n1 s * E1 s + n2 s * E2 s) ((E1 t * a + E2 t * b) + (n1 t * c' + n2 t * d)) t := by
  have h := (h1.mul h3).add (h2.mul h4)
  convert h using 1
  ring

theorem hess_example : (393.5 : ℝ) - 283.0 = 110.5 := by norm_num

theorem joule_drop : (20 : ℝ) * 9.81 * 2 * 20 = 7848 ∧ (0.37 : ℝ) < 7848 / (5 * 4186) ∧ (7848 : ℝ) / (5 * 4186) < 0.38 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem waterfall : (0.234 : ℝ) < 9.81 * 100 / 4186 ∧ (9.81 : ℝ) * 100 / 4186 < 0.235 := by constructor <;> norm_num

theorem kettle : (1.5 : ℝ) * 4186 * 80 = 502320 ∧ (502320 : ℝ) / 2000 < 252 := by constructor <;> norm_num

theorem nozzle : (774 : ℝ) ^ 2 < 2 * 300000 ∧ (2 : ℝ) * 300000 < 775 ^ 2 := by constructor <;> norm_num

theorem boiling : (3.10 : ℝ) < R * 373.15 / 1000 ∧ R * 373.15 / 1000 < (3.11 : ℝ) := by
  unfold R kB NA; constructor <;> norm_num

theorem battery : (1.5 : ℝ) * 2 * 3600 = 10800 ∧ (15 : ℝ) < 10800 / (70 * 9.81) := by constructor <;> norm_num

theorem heat_pump : (4 : ℝ) = 3 + 1 ∧ (1000 : ℝ) - 350 = 650 := by constructor <;> norm_num

/-! ### Joule 1850 -/

axiom J_1850 : ℝ
/-- ft·lbf/Btu; OUR bar: the range of the five published series -/
axiom J_1850_bar : (772.692 : ℝ) ≤ J_1850 ∧ J_1850 ≤ 776.045

theorem modern_outside_error_bar : J_1850 < 778.0 := by linarith [J_1850_bar.2]

theorem modern_within_one_percent : 778.0 < J_1850 * 1.01 := by linarith [J_1850_bar.1]

theorem modern_unit : |778.0 * 1.3558179 / 251.996 - (4.1859 : ℝ)| < 0.0001 := by
  rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.FirstLawMain
