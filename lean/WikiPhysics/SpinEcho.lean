import WikiPhysics.Basic

/-!
# Spin echo (הד ספין)

Exact statements:
* `refocus`: after conjugation at `τ` every phase factor `e^{iδt}` becomes `e^{iδ(t-2τ)}`, which is 1 at `t = 2τ` for every `δ`;
* `any_angle`: a pulse of angle `θ` turns `m` into `cos²(θ/2) m + sin²(θ/2) m*`; `hahn_half`: the echo of a 90° pulse is one half;
* `three_spins`: the hand example;
* `phase_weight`: `∫ F² = 2τ³/3` for the triangular weight, and `(2D γ²G² · 2τ³/3)/2 = γ²G²D (2τ)³/12`;
* `train`: `n` echoes reduce the diffusion exponent by `n²`.

Experiment (axiom):
* `D_water`: 2.5 ± 0.3 (1e-5 cm²/s) at 25 °C, Carr and Purcell 1954; the authors call 0.3 their estimated maximum error.
  `modern_within_error_bar`: the modern 2.30 (from memory) is inside. `one_over_e_time`: with this bar the single echo falls to 1/e
  between 0.19 and 0.22 s, as they report ("about 0.2 s").

Not checked: the Gaussian average of the phase, the CPMG error compensation, the statements on MRI.
-/

namespace WikiPhysics.SpinEcho

noncomputable section

open Complex

theorem refocus (δ τ t : ℝ) :
    (starRingEnd ℂ) (exp (((δ * τ : ℝ) : ℂ) * I)) * exp (((δ * (t - τ) : ℝ) : ℂ) * I) = exp (((δ * (t - 2 * τ) : ℝ) : ℂ) * I) := by
  rw [← exp_conj, ← exp_add]
  congr 1
  simp only [map_mul, conj_I, conj_ofReal]
  push_cast
  ring

theorem echo_at_two_tau (δ τ : ℝ) : exp (((δ * (2 * τ - 2 * τ) : ℝ) : ℂ) * I) = 1 := by simp

/-- `x`, `y` are the components of `m`; the pulse leaves `x` and multiplies `y` by `cos θ` -/
theorem any_angle (x y θ : ℝ) :
    x = Real.cos (θ / 2) ^ 2 * x + Real.sin (θ / 2) ^ 2 * x ∧
    y * Real.cos θ = Real.cos (θ / 2) ^ 2 * y + Real.sin (θ / 2) ^ 2 * (-y) := by
  have h1 := Real.sin_sq_add_cos_sq (θ / 2)
  have h2 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    have := Real.cos_two_mul (θ / 2)
    rwa [show 2 * (θ / 2) = θ by ring] at this
  constructor
  · linear_combination (-x) * h1
  · rw [h2]; linear_combination y * h1

theorem hahn_half : Real.sin (Real.pi / 2 / 2) ^ 2 = 1 / 2 := by
  rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem three_spins : (2.41 : ℝ) < 1 + 2 * Real.cos (Real.pi / 4) ∧ 1 + 2 * Real.cos (Real.pi / 4) < (2.42 : ℝ) := by
  rw [Real.cos_pi_div_four]
  have a : (1.41 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have b : Real.sqrt 2 < (1.42 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

theorem phase_weight (τ : ℝ) : (∫ s in (0 : ℝ)..τ, s ^ 2) + (∫ s in τ..(2 * τ), (2 * τ - s) ^ 2) = 2 * τ ^ 3 / 3 := by
  have h2 : ∫ s in τ..(2 * τ), (2 * τ - s) ^ 2 = τ ^ 3 / 3 := by
    rw [intervalIntegral.integral_comp_sub_left (fun x => x ^ 2) (2 * τ), integral_pow]
    ring_nf
  rw [h2, integral_pow]
  norm_num
  ring

theorem echo_exponent (D g τ : ℝ) : 2 * D * g ^ 2 * (2 * τ ^ 3 / 3) / 2 = g ^ 2 * D * (2 * τ) ^ 3 / 12 := by ring

theorem train (k T n : ℝ) (hn : n ≠ 0) : n * (k / 12 * (T / n) ^ 3) = k * T ^ 3 / (12 * n ^ 2) := by
  field_simp

/-! ## Water, 1954 -/

/-- self-diffusion of water at 25 °C in units of 1e-5 cm²/s = 1e-9 m²/s -/
axiom D_water : ℝ
axiom D_water_bar : (pm 2.5 0.3).mem D_water

theorem modern_within_error_bar : (pm 2.5 0.3).mem 2.30 := by
  constructor <;> norm_num

/-- `γ²G²D` in s⁻³ for γ = 2.675e8 rad/(s T), G = 0.0028 T/m -/
def rate (D : ℝ) : ℝ := (2.675e8 * 0.0028) ^ 2 * (D * 1e-9)

theorem one_over_e_time : rate D_water * 0.19 ^ 3 / 12 < 1 ∧ 1 < rate D_water * 0.22 ^ 3 / 12 := by
  have h1 : (2.5 - 0.3 : ℝ) ≤ D_water := D_water_bar.1
  have h2 : D_water ≤ (2.5 + 0.3 : ℝ) := D_water_bar.2
  unfold rate
  norm_num
  constructor <;> linarith

theorem one_second : (116 : ℝ) < rate 2.5 * 1 ^ 3 / 12 ∧ rate 2.5 * 1 ^ 3 / 12 < (118 : ℝ) ∧
    (0.12 : ℝ) < rate 2.5 * 1 ^ 3 / (12 * 30 ^ 2) ∧ rate 2.5 * 1 ^ 3 / (12 * 30 ^ 2) < (0.14 : ℝ) := by
  unfold rate
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end

end WikiPhysics.SpinEcho
