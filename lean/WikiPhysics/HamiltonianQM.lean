import WikiPhysics.Basic

/-!
# Hamiltonian (quantum mechanics)

Checks for the Hebrew article "המילטוניאן (מכניקת הקוונטים)":

* integration by parts for the kinetic term: `∫ψψ'' = [ψψ'] − ∫ψ'²`, so `⟨T⟩ ≥ 0` and `⟨H⟩ ≥ V_min`;
* Gaussian trial state in a harmonic well: `ħ²/(8ms) + mω²s/2 − ħω/2 = (ħ − 2mωs)²/(8ms) ≥ 0` (`s = σ²`);
* a symmetry maps eigenvectors to eigenvectors with the same eigenvalue (linear maps);
* counterexample: `U = diag(1, −1)` commutes with `H = diag(1, 2)`, `U ≠ 1`, `U² = 1`, yet `H` has no
  degenerate eigenvalue — so "a nontrivial commuting unitary implies degeneracy" is false as stated;
* the three-dimensional oscillator potential splits into three one-dimensional ones;
* two-level system on resonance: `a₁ = cos(Ωt/2)`, `a₂ = −i sin(Ωt/2)` satisfy the Schrödinger equation
  (real and imaginary parts) and keep `|a₁|² + |a₂|² = 1`;
* Hamilton's equations: with `π = iħa*`, `∂⟨H⟩/∂π = (1/iħ) ∂⟨H⟩/∂a*`;
* rigid rotor CO: `B_e = h/(8π² μ r_e²)` = 57.89836–57.89837 GHz, and the J = 0 → 1 line
  `2(B_e − α_e/2) − 4D` lies within 100 kHz of the measured 115.2712018 GHz (an axiom; the window is the
  precision of the spectroscopic constants used, the measurement itself is sharper).
-/

namespace WikiPhysics.HamiltonianQM

open WikiPhysics

/-! ### Kinetic energy is non-negative -/

theorem kinetic_ibp (ψ ψ' ψ'' : ℝ → ℝ) (a b : ℝ)
    (h1 : ∀ x ∈ Set.uIcc a b, HasDerivAt ψ (ψ' x) x)
    (h2 : ∀ x ∈ Set.uIcc a b, HasDerivAt ψ' (ψ'' x) x)
    (c1 : Continuous ψ') (c2 : Continuous ψ'') :
    ∫ x in a..b, ψ x * ψ'' x = ψ b * ψ' b - ψ a * ψ' a - ∫ x in a..b, ψ' x * ψ' x :=
  intervalIntegral.integral_mul_deriv_eq_deriv_mul h1 h2 (c1.intervalIntegrable a b) (c2.intervalIntegrable a b)

theorem energy_ge_Vmin (T Vavg Vmin : ℝ) (hT : 0 ≤ T) (hV : Vmin ≤ Vavg) : Vmin ≤ T + Vavg := by
  linarith

/-! ### Gaussian trial state -/

theorem gaussian_identity (ħ m ω s : ℝ) (hm : m ≠ 0) (hs : s ≠ 0) :
    ħ ^ 2 / (8 * m * s) + m * ω ^ 2 * s / 2 - ħ * ω / 2 = (ħ - 2 * m * ω * s) ^ 2 / (8 * m * s) := by
  field_simp <;> ring

theorem gaussian_bound (ħ m ω s : ℝ) (hm : 0 < m) (hs : 0 < s) :
    ħ * ω / 2 ≤ ħ ^ 2 / (8 * m * s) + m * ω ^ 2 * s / 2 := by
  have h := gaussian_identity ħ m ω s hm.ne' hs.ne'
  have : 0 ≤ (ħ - 2 * m * ω * s) ^ 2 / (8 * m * s) := by positivity
  linarith

/-! ### Symmetry and degeneracy -/

theorem symmetry_eigen {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (U H : M →ₗ[R] M) (hc : U ∘ₗ H = H ∘ₗ U) (E : R) (a : M) (ha : H a = E • a) :
    H (U a) = E • U a := by
  have := LinearMap.congr_fun hc a
  simp only [LinearMap.comp_apply] at this
  rw [← this, ha, map_smul]

def Hd : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
def Ud : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]

theorem counter_commutes : Ud * Hd = Hd * Ud := by
  unfold Ud Hd
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  ring

theorem counter_unitary : Ud * Ud = 1 := by
  unfold Ud
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp

theorem counter_nontrivial : Ud ≠ 1 := by
  intro h
  have := congr_fun (congr_fun h 1) 1
  simp [Ud] at this
  norm_num at this

/-- The two eigenvalues of `H` differ: no degeneracy. -/
theorem counter_nondegenerate : Hd 0 0 ≠ Hd 1 1 := by
  simp [Hd]

/-! ### Separation of the 3D oscillator -/

theorem ho3d (k x y z : ℝ) : k / 2 * (x ^ 2 + y ^ 2 + z ^ 2) = k / 2 * x ^ 2 + k / 2 * y ^ 2 + k / 2 * z ^ 2 := by
  ring

/-! ### Two-level system on resonance (ħ = 1, H = (Ω/2)σ_x) -/

theorem rabi_a1 (Ω t : ℝ) :
    HasDerivAt (fun t => Real.cos (Ω * t / 2)) (-(Ω / 2) * Real.sin (Ω * t / 2)) t := by
  have := (((hasDerivAt_id' t).const_mul Ω).div_const 2).cos
  refine this.congr_deriv ?_
  ring

theorem rabi_a2 (Ω t : ℝ) :
    HasDerivAt (fun t => Real.sin (Ω * t / 2)) ((Ω / 2) * Real.cos (Ω * t / 2)) t := by
  have := (((hasDerivAt_id' t).const_mul Ω).div_const 2).sin
  refine this.congr_deriv ?_
  ring

/-- With `a₁ = c`, `a₂ = −i s`: `i ȧ₁ = (Ω/2) a₂` and `i ȧ₂ = (Ω/2) a₁`. -/
theorem rabi_schrodinger (Ω c s : ℂ) :
    Complex.I * (-(Ω / 2) * s) = Ω / 2 * (-Complex.I * s) ∧
      Complex.I * (-Complex.I * (Ω / 2 * c)) = Ω / 2 * c := by
  constructor
  · ring
  · rw [show Complex.I * (-Complex.I * (Ω / 2 * c)) = -(Complex.I * Complex.I) * (Ω / 2 * c) by ring,
      Complex.I_mul_I]
    ring

theorem rabi_norm (θ : ℝ) : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := by
  rw [add_comm]; exact Real.sin_sq_add_cos_sq θ

/-! ### Hamilton's equations -/

theorem hamilton_form (ħ adot : ℂ) (hħ : ħ ≠ 0) :
    1 / (Complex.I * ħ) * (Complex.I * ħ * adot) = adot := by
  have : Complex.I * ħ ≠ 0 := mul_ne_zero Complex.I_ne_zero hħ
  field_simp

/-! ### Rigid rotor: carbon monoxide -/

/-- Reduced mass of ¹²C¹⁶O (kg) and equilibrium bond length (m). -/
noncomputable def mu : ℝ := 12 * 15.99491462 / (12 + 15.99491462) * 1.66053906892e-27
def re : ℝ := 1.128323e-10

noncomputable def Be : ℝ := h / (8 * Real.pi ^ 2 * mu * re ^ 2)

/-- Vibration–rotation constant `α_e` and centrifugal constant `D` (cm⁻¹ times c, in Hz). -/
def ae : ℝ := 0.017504 * 2.99792458e10
def Dc : ℝ := 6.1215e-6 * 2.99792458e10

noncomputable def nu10 : ℝ := 2 * (Be - ae / 2) - 4 * Dc

theorem Be_bounds : (57.89836e9 : ℝ) < Be ∧ Be < (57.89837e9 : ℝ) := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  have hP1 : (3.14159265358979323846 : ℝ) ^ 2 < Real.pi ^ 2 :=
    pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have hP2 : Real.pi ^ 2 < (3.14159265358979323847 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ h2 Real.pi_pos.le (by norm_num)
  have hpos : 0 < Real.pi ^ 2 := by positivity
  unfold Be h mu re
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-- Measured frequency of the CO J = 0 → 1 line (Hz), 100 kHz comparison window. -/
axiom co_line : ℝ
axiom co_line_bar : (pm 115.2712018e9 1e5).mem co_line

theorem co_within_error_bar : (pm 115.2712018e9 1e5).mem nu10 := by
  obtain ⟨b1, b2⟩ := Be_bounds
  unfold nu10 ae Dc
  constructor <;> norm_num <;> linarith

end WikiPhysics.HamiltonianQM
