import WikiPhysics.Basic

/-!
# Tempered glass (זכוכית מחוסמת)

* **Residual-stress profile (exact).** With the normalized coordinate `s = z/h ∈ [−1/2, 1/2]`
  and the parabolic profile `σ(s) = σ_m (1 − 12 s²)`:
  - `zero_net_force`: `∫_{−1/2}^{1/2} (1 − 12 s²) ds = 0` (free plate: no net force);
  - `surface_stress`: `σ(±1/2) = −2 σ_m` (surface compression is twice the core tension);
  - `zero_crossing` and `compression_depth`: the stress vanishes at `s = 1/(2√3)`, so the
    compressive layer is `1/2 − 1/(2√3) ∈ (0.2113, 0.2114)` of the thickness;
  - `energy_integral`: `∫_{−1/2}^{1/2} (1 − 12 s²)² ds = 4/5`.
* **Worked numbers.** Frozen-in thermal model `K = Eα/(1 − ν) = 70·10⁹ · 9·10⁻⁶ / 0.78 ∈
  (8.07, 8.08) × 10⁵ Pa/K`, surface stress `(2/3) · 100 · K ∈ (53.8, 53.9)` MPa and the
  temperature difference `1.5 · 10⁸ / K ∈ (185.7, 185.8)` K needed for 100 MPa; stored energy
  `0.78 · (50 MPa)² · 0.8 · 0.01 m / 70 GPa ∈ (222.8, 222.9)` J/m²; unit conversions
  `69 MPa ∈ (10007, 10008)` psi and `100 MPa ∈ (14503, 14504)` psi.
* **Material input (axiom; the bar is ours).** The fracture toughness of soda-lime glass is
  usually quoted as about 0.75 MPa·√m; the axiom is `K_IC ∈ 0.75 ± 0.05` (our bar).
  `griffith_strength_prediction` derives that a 20 μm surface flaw (`Y = 1.12`) limits annealed
  glass to between 78 and 91 MPa. This is a prediction, not compared with a measured strength,
  so there is no `*_within_error_bar` theorem.
* **Not checked.** The physics of the frozen-in model, the ion-exchange depths, the standards'
  thresholds (69 MPa, 24–52 MPa; quoted from ASTM C1048 as cited by the English article), and
  the factor "four times stronger".
-/

namespace WikiPhysics.TemperedGlass
open WikiPhysics Real

noncomputable section

/-! ## The parabolic profile -/

theorem zero_net_force : ∫ s in (-1/2 : ℝ)..(1/2), (1 - 12 * s ^ 2) = 0 := by
  have hd : ∀ x ∈ Set.uIcc (-1/2 : ℝ) (1/2), HasDerivAt (fun x => x - 4 * x ^ 3) (1 - 12 * x ^ 2) x := by
    intro x _
    have := (hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).const_mul 4)
    convert this using 1
    first | ring | (simp; ring) | (norm_num; ring) | norm_num | simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
    apply Continuous.intervalIntegrable; fun_prop)]
  norm_num

theorem surface_stress (σm : ℝ) : σm * (1 - 12 * (1/2 : ℝ) ^ 2) = -2 * σm ∧
    σm * (1 - 12 * (-1/2 : ℝ) ^ 2) = -2 * σm := by
  constructor <;> ring

theorem zero_crossing : 1 - 12 * (1 / (2 * sqrt 3)) ^ 2 = (0 : ℝ) := by
  have h3 : sqrt 3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have hp : sqrt 3 ≠ 0 := by positivity
  rw [div_pow, mul_pow, h3]; norm_num

theorem compression_depth :
    (0.2113 : ℝ) < 1/2 - 1 / (2 * sqrt 3) ∧ 1/2 - 1 / (2 * sqrt 3) < (0.2114 : ℝ) := by
  have h3 : sqrt 3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have hs : 0 ≤ sqrt 3 := sqrt_nonneg 3
  have lo : (1.73205 : ℝ) < sqrt 3 := by nlinarith
  have hi : sqrt 3 < (1.73206 : ℝ) := by nlinarith
  have hp : (0 : ℝ) < 2 * sqrt 3 := by linarith
  constructor
  · have : 1 / (2 * sqrt 3) < (0.2887 : ℝ) := by rw [div_lt_iff₀ hp]; linarith
    linarith
  · have : (0.2886 : ℝ) < 1 / (2 * sqrt 3) := by rw [lt_div_iff₀ hp]; linarith
    linarith

theorem energy_integral : ∫ s in (-1/2 : ℝ)..(1/2), (1 - 12 * s ^ 2) ^ 2 = 4 / 5 := by
  have hd : ∀ x ∈ Set.uIcc (-1/2 : ℝ) (1/2),
      HasDerivAt (fun x => x - 8 * x ^ 3 + 144 / 5 * x ^ 5) ((1 - 12 * x ^ 2) ^ 2) x := by
    intro x _
    have := ((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).const_mul 8)).add
      ((hasDerivAt_pow 5 x).const_mul (144 / 5))
    convert this using 1
    first | ring | (simp; ring) | (norm_num; ring) | norm_num | simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
    apply Continuous.intervalIntegrable; fun_prop)]
  norm_num

/-! ## Worked numbers -/

theorem frozen_in_K : (8.07e5 : ℝ) < 70e9 * 9e-6 / 0.78 ∧ (70e9 : ℝ) * 9e-6 / 0.78 < 8.08e5 := by
  constructor <;> norm_num

theorem frozen_in_surface :
    (53.8e6 : ℝ) < 2 / 3 * 100 * (70e9 * 9e-6 / 0.78) ∧ (2 / 3 : ℝ) * 100 * (70e9 * 9e-6 / 0.78) < 53.9e6 := by
  constructor <;> norm_num

theorem frozen_in_dT :
    (185.7 : ℝ) < 1.5e8 / (70e9 * 9e-6 / 0.78) ∧ (1.5e8 : ℝ) / (70e9 * 9e-6 / 0.78) < 185.8 := by
  constructor <;> norm_num

theorem stored_energy :
    (222.8 : ℝ) < 0.78 * (50e6) ^ 2 * 0.8 * 0.01 / 70e9 ∧ (0.78 : ℝ) * (50e6) ^ 2 * 0.8 * 0.01 / 70e9 < 222.9 := by
  constructor <;> norm_num

theorem psi_69 : (10007 : ℝ) < 69e6 / 6894.757 ∧ (69e6 : ℝ) / 6894.757 < 10008 := by
  constructor <;> norm_num

theorem psi_100 : (14503 : ℝ) < 100e6 / 6894.757 ∧ (100e6 : ℝ) / 6894.757 < 14504 := by
  constructor <;> norm_num

/-! ## Griffith strength of annealed glass -/

/-- Fracture toughness of soda-lime glass, MPa·√m. -/
axiom KIC : ℝ
/-- `0.75 ± 0.05` (our bar). -/
axiom KIC_bar : (pm 0.75 0.05).mem KIC

/-- `σ_f = K_IC / (Y √(π a))`, MPa, for `a = 20 μm`, `Y = 1.12`. -/
def sigma_f : ℝ := KIC / (1.12 * sqrt (π * 2e-5))

theorem griffith_strength_prediction : 78 < sigma_f ∧ sigma_f < 91 := by
  obtain ⟨k1, k2⟩ := KIC_bar
  simp only [pm] at k1 k2
  have h1 := pi_gt_d4; have h2 := pi_lt_d4
  -- √(π · 2·10⁻⁵) lies between 0.007926 and 0.007927
  have slo : (0.007926 : ℝ) < sqrt (π * 2e-5) := by
    rw [show (0.007926 : ℝ) = sqrt (0.007926 ^ 2) from (sqrt_sq (by norm_num)).symm]
    exact sqrt_lt_sqrt (by norm_num) (by nlinarith)
  have shi : sqrt (π * 2e-5) < (0.007927 : ℝ) := by
    rw [show (0.007927 : ℝ) = sqrt (0.007927 ^ 2) from (sqrt_sq (by norm_num)).symm]
    exact sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hd : (0 : ℝ) < 1.12 * sqrt (π * 2e-5) := by positivity
  unfold sigma_f
  constructor
  · rw [lt_div_iff₀ hd]; nlinarith
  · rw [div_lt_iff₀ hd]; nlinarith

end

end WikiPhysics.TemperedGlass
