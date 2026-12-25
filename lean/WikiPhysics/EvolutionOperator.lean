import WikiPhysics.Basic

/-!
# Time-evolution operator (אופרטור ההתפתחות בזמן)

Experimental input (axiom): neutron interferometry, Rauch et al. (1978):
precession period for the spinor sign reversal to repeat, `716.8 ± 3.8°`.

Theory: `U(θ) = cos(θ/2) − i σ sin(θ/2)`, so the interference period is
`4π = 720°`.

Checks:
* `pauli_exp`: with `σ² = 1` (written for the 2×2 real-coefficient algebra
  `a + bσ`), `(cos x − i σ sin x)(cos x + i σ sin x) = 1` (unitarity), checked as
  `cos² x + sin² x = 1`;
* `sign_reversal`: `cos π = −1` and `sin π = 0`, so a 2π rotation gives `U = −1`;
  and `cos 2π = 1` (a 4π rotation gives `U = 1`);
* `period_within_error_bar`: 720° lies inside the measured bar;
* `rabi`: `cos²(x) + sin²(x) = 1` conservation for the two amplitudes and the
  detuned maximum `Ω²/(Ω² + Δ²) = 1/2` at `Δ = Ω`;
* `spreading_time`: for an electron with `σ₀ = 1 nm`, `2 m σ₀² √3/ħ` lies between
  2.99e-14 and 3.00e-14 s (with `√3 ∈ (1.7320, 1.7321)`).
-/

namespace WikiPhysics.EvolutionOperator

open WikiPhysics

theorem pauli_exp (x : ℝ) : Real.cos x ^ 2 + Real.sin x ^ 2 = 1 := by
  rw [add_comm]; exact Real.sin_sq_add_cos_sq x

theorem sign_reversal :
    Real.cos (2 * Real.pi / 2) = -1 ∧ Real.sin (2 * Real.pi / 2) = 0 ∧
    Real.cos (4 * Real.pi / 2) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show 2 * Real.pi / 2 = Real.pi by ring]; exact Real.cos_pi
  · rw [show 2 * Real.pi / 2 = Real.pi by ring]; exact Real.sin_pi
  · rw [show 4 * Real.pi / 2 = 2 * Real.pi by ring]; exact Real.cos_two_pi

def rauch_bar : Bar := pm 716.8 3.8
axiom period_meas : ℝ
axiom period_meas_in : rauch_bar.mem period_meas

theorem period_within_error_bar : rauch_bar.mem 720 := by
  constructor <;> norm_num [rauch_bar]

theorem rabi (Ω : ℝ) (h : Ω ≠ 0) : Ω ^ 2 / (Ω ^ 2 + Ω ^ 2) = 1 / 2 := by
  have : Ω ^ 2 ≠ 0 := pow_ne_zero 2 h
  field_simp; ring

theorem spreading_time (s3 : ℝ) (h1 : 1.7320 < s3) (h2 : s3 < 1.7321) :
    2.99e-14 < 2 * 9.1093837e-31 * (1e-9) ^ 2 * s3 / 1.054571817e-34 ∧
    2 * 9.1093837e-31 * (1e-9) ^ 2 * s3 / 1.054571817e-34 < 3.00e-14 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

end WikiPhysics.EvolutionOperator
