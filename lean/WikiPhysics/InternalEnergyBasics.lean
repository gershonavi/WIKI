import Mathlib

/-!
# Internal energy — אנרגיה פנימית

* `path_independent`: for U = (3/2)pV the two rectangular paths from (p,V) to (2p,2V) have different W and Q and the same ΔU = 4.5 pV.
* `kinetic`: U = N·½mv² and pV = ⅓Nmv² give U = (3/2)pV.
* `ideal_gas_no_volume`: T·∂p/∂T − p = 0 for p = nRT/V; `van_der_waals_pressure`: it is a/V² for the van der Waals gas (derivative in T proved).
* `free_expansion`: argon, 1 → 2 litres: −5.4 to −5.5 K. `evaporation`, `two_levels`, `mass_of_heat`, `heated_room`, `lift`: worked numbers.
* `state_equation`: the two derivatives pV = (2/3)U and T = 2U/(3Nk) of the fundamental equation give pV = NkT (only this algebra is checked).
* `joule_water`: Joule's published raw numbers reproduce his 773.64 ft·lbf.
No experimental axiom: Joule gave no error bar. `joule_spread` shows that his five results differ by less than 3.5 from each other and that all are
more than 2 below the modern 778.17, so their scatter is NOT a measure of the error.
-/

namespace WikiPhysics.InternalEnergyBasics

noncomputable section

def U (p V : ℝ) : ℝ := 3 / 2 * (p * V)

theorem path_independent (p V : ℝ) :
    U (2 * p) (2 * V) - U p V = 9 / 2 * (p * V) ∧ (2 * p) * (2 * V - V) = 2 * (p * V) ∧ p * (2 * V - V) = p * V ∧
      9 / 2 * (p * V) + 2 * (p * V) = 13 / 2 * (p * V) ∧ 9 / 2 * (p * V) + p * V = 11 / 2 * (p * V) := by
  unfold U; refine ⟨by ring, by ring, by ring, by ring, by ring⟩

theorem kinetic (N m w p V : ℝ) (h : p * V = 1 / 3 * N * m * w) : N * (1 / 2 * m * w) = U p V := by
  unfold U; rw [h]; ring

theorem ideal_gas_no_volume (n R V T : ℝ) : HasDerivAt (fun t : ℝ => n * R / V * t) (n * R / V) T ∧ T * (n * R / V) - n * R / V * T = 0 := by
  constructor
  · have h := (hasDerivAt_id' T).const_mul (n * R / V)
    refine h.congr_deriv ?_
    ring
  · ring

theorem van_der_waals_pressure (R V a b T : ℝ) :
    HasDerivAt (fun t : ℝ => R / (V - b) * t - a / V ^ 2) (R / (V - b)) T ∧
      T * (R / (V - b)) - (R / (V - b) * T - a / V ^ 2) = a / V ^ 2 := by
  constructor
  · have h := ((hasDerivAt_id' T).const_mul (R / (V - b))).sub_const (a / V ^ 2)
    refine h.congr_deriv ?_
    ring
  · ring

theorem free_expansion : (67.7 : ℝ) < 0.1355 * (1 / 1e-3 - 1 / 2e-3) ∧ (0.1355 : ℝ) * (1 / 1e-3 - 1 / 2e-3) < 67.8 ∧
    (5.4 : ℝ) < 67.75 / (1.5 * 8.314) ∧ (67.75 : ℝ) / (1.5 * 8.314) < 5.5 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem state_equation (U0 N k T p V : ℝ) (hN : N * k ≠ 0) (h1 : p * V = 2 / 3 * U0) (h2 : T = 2 * U0 / (3 * (N * k))) : p * V = N * k * T := by
  have e : N * k * (2 * U0 / (3 * (N * k))) = 2 / 3 * U0 * ((N * k) / (N * k)) := by ring
  rw [h1, h2, e, div_self hN, mul_one]

theorem evaporation : (37.5 : ℝ) < 40.66 - 8.314e-3 * 373.15 ∧ (40.66 : ℝ) - 8.314e-3 * 373.15 < 37.6 ∧ (0.92 : ℝ) < 37.55 / 40.66 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem argon_nitrogen : (3.74 : ℝ) < 1.5 * 8.314 * 300 / 1000 ∧ (1.5 : ℝ) * 8.314 * 300 / 1000 < 3.75 ∧ (6.23 : ℝ) < 2.5 * 8.314 * 300 / 1000 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem two_levels : 0.268 < 1 / (Real.exp 1 + 1) ∧ 1 / (Real.exp 1 + 1) < 0.27 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  constructor
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

/-- air in a heated room at constant pressure: U = (5/2)pV does not change, 3.4 % of the air leaves -/
theorem heated_room : (1.26e7 : ℝ) < 5 / 2 * 101325 * 50 ∧ (5 : ℝ) / 2 * 101325 * 50 < 1.27e7 ∧ (0.034 : ℝ) < 1 - 283.15 / 293.15 ∧
    (1 : ℝ) - 283.15 / 293.15 < 0.035 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem lift : (426 : ℝ) < 4186 / 9.81 ∧ (4186 : ℝ) / 9.81 < 427 := by constructor <;> norm_num

theorem mass_of_heat : (4.6e-12 : ℝ) < 4186 * 100 / 299792458 ^ 2 ∧ (4186 : ℝ) * 100 / 299792458 ^ 2 < 4.7e-12 := by constructor <;> norm_num

/-- 403315 grains falling 1260.096 inches in total; 97470.2 grains of water warmed by 0.563209 °F; 7000 grains = 1 lb.
Joule's correction for the elasticity of the string, about 17 foot-pounds, brings the total to 6067.1 -/
theorem joule_water : (6050 : ℝ) < 403315 / 7000 * (1260.096 / 12) ∧ (403315 : ℝ) / 7000 * (1260.096 / 12) < 6051 ∧
    |(6067.1 : ℝ) / (97470.2 / 7000 * 0.563209) - 773.64| < 0.01 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [abs_lt]; constructor <;> norm_num

theorem joule_spread : ∀ x ∈ ({772.692, 774.083, 775.352, 776.045, 773.930} : Finset ℚ), 772.6 < x ∧ x < 772.6 + 3.5 ∧ x + 2 < 778.17 := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with h | h | h | h | h <;> rw [h] <;> norm_num

end

end WikiPhysics.InternalEnergyBasics
