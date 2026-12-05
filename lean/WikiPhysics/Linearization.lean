import WikiPhysics.Basic

/-!
# Linearization (ליניאריזציה)

* The tangent-line approximation of √x at 4 and its error at 4.001.
* The tangent line of a concave function lies above it; for x² the error is exactly h².
* Small-angle approximation sin θ ≈ θ: relative error below 1 % for θ ≤ 0.2 rad.
* Pendulum: Jacobians at θ = 0 (center, J² = −ω²·1) and at θ = π (saddle, real eigenvalues ±ω).
* Pt100 platinum thermometer (IEC 60751, Callendar–Van Dusen): the linear model with
  α = 0.00385 /°C is within the Class A tolerance at 100 °C but is excluded at 400 °C.
-/

namespace WikiPhysics.Linearization

open Real

/-- The linearization of √x at a = 4. -/
noncomputable def sqrtLin (x : ℝ) : ℝ := 2 + (x - 4) / 4

theorem sqrtLin_value : sqrtLin 4.001 = 2.00025 := by
  norm_num [sqrtLin]

/-- The true value lies below the tangent line … -/
theorem sqrt_upper : √(4.001 : ℝ) < 2.00025 - 1e-8 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- … but by less than 2·10⁻⁸. -/
theorem sqrt_lower : (2.00025 : ℝ) - 2e-8 < √(4.001 : ℝ) := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

/-- Relative error below 10⁻⁸ ("less than a millionth of a percent"). -/
theorem sqrt_rel_error : (2.00025 - √(4.001 : ℝ)) / √(4.001 : ℝ) < 1e-8 := by
  have h1 := sqrt_lower
  have h2 : (2 : ℝ) < √(4.001 : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- √ is concave: it lies below each tangent line. -/
theorem sqrt_below_tangent (h : ℝ) (hh : -4 ≤ h) : √(4 + h) ≤ 2 + h / 4 := by
  rw [Real.sqrt_le_iff]
  constructor
  · linarith
  · nlinarith [sq_nonneg h]

/-- For f(x) = x² the error of the tangent line is exactly h². -/
theorem square_tangent_error (a h : ℝ) : (a + h) ^ 2 - (a ^ 2 + 2 * a * h) = h ^ 2 := by
  ring

/-- sin θ < θ for θ > 0 (the approximation always overestimates). -/
theorem sin_below (θ : ℝ) (h0 : 0 < θ) : 0 < θ - sin θ := by
  have := Real.sin_lt h0; linarith

/-- Small-angle approximation: relative error below 1 % for 0 < θ ≤ 0.2 rad (11.5°). -/
theorem small_angle (θ : ℝ) (h0 : 0 < θ) (h1 : θ ≤ 0.2) : (θ - sin θ) / θ < 0.01 := by
  have hs := Real.sin_gt_sub_cube h0 (by linarith)
  have hθ2 : θ ^ 2 ≤ 0.04 := by nlinarith
  have hθ3 : θ ^ 3 ≤ 0.04 * θ := by nlinarith
  rw [div_lt_iff₀ h0]
  linarith

/-! ## The pendulum θ'' = −ω² sin θ, written as x = (θ, θ') -/

/-- The derivative of the force term, −ω² cos θ₀, is the lower-left Jacobian entry. -/
theorem force_deriv (ω θ₀ : ℝ) :
    HasDerivAt (fun θ => -ω ^ 2 * sin θ) (-ω ^ 2 * cos θ₀) θ₀ :=
  (Real.hasDerivAt_sin θ₀).const_mul (-ω ^ 2)

theorem slope_at_bottom (ω : ℝ) : -ω ^ 2 * cos 0 = -ω ^ 2 := by simp
theorem slope_at_top (ω : ℝ) : -ω ^ 2 * cos π = ω ^ 2 := by simp

def J0 (ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -ω ^ 2, 0]
def Jpi (ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; ω ^ 2, 0]

theorem J0_trace (ω : ℝ) : (J0 ω).trace = 0 := by
  simp [J0, Matrix.trace_fin_two]

theorem J0_det (ω : ℝ) : (J0 ω).det = ω ^ 2 := by
  simp [J0, Matrix.det_fin_two]

/-- J² = −ω²·1: the linearized motion is harmonic oscillation (eigenvalues ±iω, a center). -/
theorem J0_sq (ω : ℝ) : J0 ω * J0 ω = -(ω ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J0, Matrix.mul_apply, Fin.sum_univ_two] <;> (try ring)

theorem Jpi_det (ω : ℝ) : (Jpi ω).det = -ω ^ 2 := by
  simp [Jpi, Matrix.det_fin_two]

/-- At the top, (1, ω) is an eigenvector with eigenvalue +ω: a growing mode, a saddle. -/
theorem Jpi_unstable (ω : ℝ) : Matrix.mulVec (Jpi ω) ![1, ω] = ω • ![1, ω] := by
  ext i
  fin_cases i <;> simp [Jpi, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

theorem Jpi_stable_dir (ω : ℝ) : Matrix.mulVec (Jpi ω) ![1, -ω] = (-ω) • ![1, -ω] := by
  ext i
  fin_cases i <;> simp [Jpi, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-! ## Pt100 resistance thermometer (IEC 60751) -/

def cvdA : ℝ := 3.9083e-3
def cvdB : ℝ := -5.775e-7

/-- Callendar–Van Dusen, T ≥ 0 °C, R₀ = 100 Ω. -/
def cvd (T : ℝ) : ℝ := 100 * (1 + cvdA * T + cvdB * T ^ 2)

/-- The industry linear model, α = 0.00385 /°C. -/
def linR (T : ℝ) : ℝ := 100 * (1 + 0.00385 * T)

/-- α is the secant slope between 0 and 100 °C, not the tangent slope A at 0 °C. -/
theorem alpha_is_secant : (cvd 100 - cvd 0) / (100 * 100) = 0.003850555 := by
  norm_num [cvd, cvdA, cvdB]

theorem tangent_slope_differs : cvdA - 0.00385 > 5e-5 := by
  norm_num [cvdA]

/-- A Class A Pt100 at 100 °C: 138.51 Ω, tolerance ±0.35 °C ≈ ±0.13 Ω. -/
axiom R100 : ℝ
axiom R100_bar : (pm 138.51 0.13).mem R100

/-- A Class A Pt100 at 400 °C: 247.09 Ω, tolerance ±0.95 °C ≈ ±0.33 Ω. -/
axiom R400 : ℝ
axiom R400_bar : (pm 247.09 0.33).mem R400

theorem cvd_within_error_bar_100 : (pm 138.51 0.13).mem (cvd 100) := by
  constructor <;> norm_num [cvd, cvdA, cvdB]

theorem cvd_within_error_bar_400 : (pm 247.09 0.33).mem (cvd 400) := by
  constructor <;> norm_num [cvd, cvdA, cvdB]

/-- Near the linearization range the linear model is still fine … -/
theorem linear_within_error_bar_100 : (pm 138.51 0.13).mem (linR 100) := by
  constructor <;> norm_num [linR]

/-- … but at 400 °C it is excluded: 254.0 Ω against 247.09 ± 0.33 Ω. -/
theorem linear_excluded_400 : ¬ (pm 247.09 0.33).mem (linR 400) := by
  rintro ⟨_, h2⟩
  norm_num [linR] at h2

/-- The size of the miss: 6.9 Ω, about 18 °C at 0.38 Ω/°C. -/
theorem linear_miss_400 : linR 400 - cvd 400 = 6.908 := by
  norm_num [linR, cvd, cvdA, cvdB]

end WikiPhysics.Linearization
