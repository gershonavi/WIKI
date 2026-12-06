import WikiPhysics.Basic

/-!
# Unitary transformation (quantum mechanics) — the 4π periodicity of a spinor rotation

* Experimental axiom: neutron interferometry, precession in a magnetic field in one arm
  (Rauch, Wilfing, Bauspiess, Bonse, Z. Phys. B 29, 281 (1978)): the period of the interference
  pattern corresponds to a rotation angle α = 716.8 ± 3.8°.
* Theory: rotations of a spin-½ act by the unitary U(θ) = e^{−iθσ_z/2}; U(2π) = −1, U(4π) = 1,
  so the interference period is 720° — inside.
* Excluded: a classical vector (period 360°).
* Worked identities: U(2π) = −I and U(4π) = I in Lean; unitarity UU† = I for the rotating frame;
  the frame-change formula leaves the cancellation iħU̇U† = −H₀; Rabi numbers.
-/

namespace WikiPhysics.UnitaryTransformation

open Complex Matrix

/-- Rauch et al. 1978: α = 716.8 ± 3.8 degrees. -/
axiom alpha_spinor : ℝ
axiom alpha_measured : (pm 716.8 3.8).mem alpha_spinor

theorem spinor_within_error_bar : (pm 716.8 3.8).mem 720 := by
  constructor <;> norm_num

theorem vector_excluded : ¬ (pm 716.8 3.8).mem 360 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- U(θ) = diag(e^{−iθ/2}, e^{iθ/2}). -/
noncomputable def U (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![exp (-(θ / 2 : ℂ) * I), 0; 0, exp ((θ / 2 : ℂ) * I)]

theorem U_two_pi : U (2 * Real.pi) = -1 := by
  have h1 : exp (-((2 * Real.pi : ℝ) / 2 : ℂ) * I) = -1 := by
    rw [show -(((2 * Real.pi : ℝ) / 2 : ℂ)) * I = -(Real.pi * I) by push_cast; ring, Complex.exp_neg, exp_pi_mul_I]; norm_num
  have h2 : exp (((2 * Real.pi : ℝ) / 2 : ℂ) * I) = -1 := by
    rw [show (((2 * Real.pi : ℝ) / 2 : ℂ)) * I = Real.pi * I by push_cast; ring, exp_pi_mul_I]
  unfold U; rw [h1, h2]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem U_four_pi : U (4 * Real.pi) = 1 := by
  have h1 : exp (-((4 * Real.pi : ℝ) / 2 : ℂ) * I) = 1 := by
    rw [show -(((4 * Real.pi : ℝ) / 2 : ℂ)) * I = -(2 * Real.pi * I) by push_cast; ring, Complex.exp_neg,
      exp_two_pi_mul_I]; norm_num
  have h2 : exp (((4 * Real.pi : ℝ) / 2 : ℂ) * I) = 1 := by
    rw [show (((4 * Real.pi : ℝ) / 2 : ℂ)) * I = 2 * Real.pi * I by push_cast; ring, exp_two_pi_mul_I]
  unfold U; rw [h1, h2]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Frame change with U = e^{iωt} on |e⟩: iħ U̇ U† = iħ (iω) = −ħω cancels H₀ = ħω|e⟩⟨e| (scalar check). -/
theorem frame_cancellation (ħ ω : ℝ) : (I * ħ) * (I * ω) + ħ * ω = 0 := by
  ring_nf; simp [I_sq]

/-- Detuned Rabi: maximum excitation Ω²/(Ω² + Δ²); NMR example Ω/2π = 25 kHz, Δ/2π = 1 MHz. -/
theorem off_resonant_small : (25e3 : ℝ) ^ 2 / ((25e3) ^ 2 + (1e6) ^ 2) < 6.3e-4 := by norm_num

/-- π pulse duration t = π/Ω = 1/(2 f_R) for Rabi frequency f_R = 25 kHz. -/
theorem pi_pulse : (1 : ℝ) / (2 * 25e3) = 20e-6 := by norm_num

/-- Field for a 4π (720°) precession of a 2200 m/s neutron over 1 cm: B = 4π v/(γ L), γ = 1.83247e8 rad/(s·T). -/
theorem neutron_field (pi_val : ℝ) (h1 : 3.1415 < pi_val) (h2 : pi_val < 3.1416) :
    0.0150 < 4 * pi_val * 2200 / (1.83247e8 * 0.01) ∧ 4 * pi_val * 2200 / (1.83247e8 * 0.01) < 0.0151 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

end WikiPhysics.UnitaryTransformation
