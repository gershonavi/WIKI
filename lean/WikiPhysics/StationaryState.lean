import WikiPhysics.Basic

/-!
# Stationary state (מצב סטציונרי)

Checks of the derivations and worked numbers in the article.

Exact statements:
* `phase_solves`: `f(t) = e^{-iEt/ħ}` satisfies `iħ f' = E f`;
* `phase_modulus`: `|e^{-iθ}| = 1`, so the density `|ψ f|²` equals `|ψ|²` at all times;
* `superposition_density`: density of an equal superposition of two real states with phases;
* `complex_energy`: with energy `E - iΓ/2` the survival probability is `e^{-Γt/ħ}`.

Numbers: `E₁ = 0.376` eV in a 1 nm box, period 3.67 fs, orthogonality time 1.83 fs, wavelength 1099 nm,
classical collapse time.

Experiment (one axiom):
* `tau_2p` with `tau_2p_bar`: lifetime of the 2p state of hydrogen, `1.60 ± 0.01` ns. Bickel and Goodman
  (1966) give a value close to 1.600 ns with a smaller uncertainty (quoted from memory); the bar here is
  **ours**.
* `dipole_within_error_bar`: `1/A` with `A = (4αω³/3c²)·(2¹⁵/3¹⁰)a₀²` is inside the bar. The matrix element
  `2¹⁵/3¹⁰` and the rate formula are inputs, not derived here.
* `classical_outside_error_bar`: the classical spiral time (1.6·10⁻¹¹ s) is excluded.

Not checked here: the integral `-16L/(9π²)` and the Mandelstam–Tamm bound.
-/

namespace WikiPhysics.StationaryState

noncomputable section

theorem phase_solves (E hb t : ℝ) (hh : hb ≠ 0) :
    HasDerivAt (fun s : ℝ => Complex.exp (-(Complex.I * (E / hb : ℝ)) * s))
      (-(Complex.I * (E / hb : ℝ)) * Complex.exp (-(Complex.I * (E / hb : ℝ)) * t)) t ∧
    Complex.I * hb * (-(Complex.I * (E / hb : ℝ)) * Complex.exp (-(Complex.I * (E / hb : ℝ)) * t))
      = E * Complex.exp (-(Complex.I * (E / hb : ℝ)) * t) := by
  constructor
  · have h0 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have h1 := (h0.const_mul (-(Complex.I * ((E / hb : ℝ) : ℂ)))).cexp
    refine h1.congr_deriv ?_
    ring
  · have h2 : (hb : ℂ) * ((E / hb : ℝ) : ℂ) = (E : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      field_simp
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc Complex.I * hb * (-(Complex.I * (E / hb : ℝ)) * Complex.exp (-(Complex.I * (E / hb : ℝ)) * t))
        = -(Complex.I * Complex.I) * ((hb : ℂ) * ((E / hb : ℝ) : ℂ))
            * Complex.exp (-(Complex.I * (E / hb : ℝ)) * t) := by ring
      _ = E * Complex.exp (-(Complex.I * (E / hb : ℝ)) * t) := by rw [h2, hI]; ring

/-- The phase factor has real part `cos θ` and imaginary part `-sin θ`; its modulus squared is one. -/
theorem phase_modulus (th p : ℝ) :
    (p * Real.cos th) ^ 2 + (-(p * Real.sin th)) ^ 2 = p ^ 2 := by
  have h := Real.cos_sq_add_sin_sq th
  linear_combination p ^ 2 * h

/-- `|a e^{-iα} + b e^{-iβ}|²/2` for real amplitudes. -/
theorem superposition_density (a b α β : ℝ) :
    1 / 2 * ((a * Real.cos α + b * Real.cos β) ^ 2 + (a * Real.sin α + b * Real.sin β) ^ 2)
      = 1 / 2 * a ^ 2 + 1 / 2 * b ^ 2 + a * b * Real.cos (β - α) := by
  have h1 := Real.cos_sq_add_sin_sq α
  have h2 := Real.cos_sq_add_sin_sq β
  rw [Real.cos_sub]
  linear_combination 1 / 2 * a ^ 2 * h1 + 1 / 2 * b ^ 2 * h2

/-- Amplitude `e^{-Γt/2ħ}`, squared. -/
theorem complex_energy (g t hb : ℝ) :
    Real.exp (-(g / 2) * t / hb) ^ 2 = Real.exp (-g * t / hb) := by
  rw [sq, ← Real.exp_add]
  congr 1
  ring

/-! ## Electron in a box of 1 nm -/

def hP : ℝ := 6.62607015e-34
def q : ℝ := 1.602176634e-19
def E1 : ℝ := hP ^ 2 / (8 * 9.1093837e-31 * (1e-9) ^ 2)

theorem box_E1 : 0.376 < E1 / q ∧ E1 / q < 0.3761 := by
  unfold E1 hP q; constructor <;> norm_num

theorem box_period : 3.66e-15 < hP / (3 * E1) ∧ hP / (3 * E1) < 3.67e-15 := by
  unfold E1 hP; constructor <;> norm_num

theorem box_orthogonality : 1.83e-15 < hP / (2 * (3 * E1)) ∧ hP / (2 * (3 * E1)) < 1.84e-15 := by
  unfold E1 hP; constructor <;> norm_num

theorem box_wavelength : 1099e-9 < hP * 299792458 / (3 * E1) ∧ hP * 299792458 / (3 * E1) < 1100e-9 := by
  unfold E1 hP; constructor <;> norm_num

/-! ## Decay of the 2p state of hydrogen -/

/-- Angular frequency of the 10.1988 eV transition, `ω = 2πE/h`. -/
def omega : ℝ := 2 * Real.pi * (10.1988 * q) / hP

theorem omega_bounds : 1.5493e16 < omega ∧ omega < 1.5496e16 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  unfold omega q hP
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num; linarith
  · rw [div_lt_iff₀ (by norm_num)]; norm_num; linarith

/-- Einstein coefficient of 2p → 1s. -/
def A2p : ℝ :=
  4 * 7.2973526e-3 / (3 * 299792458 ^ 2) * (2 ^ 15 / 3 ^ 10) * (5.29177e-11) ^ 2 * omega ^ 3

theorem A2p_bounds : 6.25e8 < A2p ∧ A2p < 6.27e8 := by
  obtain ⟨h1, h2⟩ := omega_bounds
  have p1 : (1.5493e16 : ℝ) ^ 3 < omega ^ 3 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have p2 : omega ^ 3 < (1.5496e16 : ℝ) ^ 3 := pow_lt_pow_left₀ h2 (by linarith) (by norm_num)
  unfold A2p
  constructor
  · norm_num at p1 ⊢; linarith
  · norm_num at p2 ⊢; linarith

/-- Measured lifetime of 2p, seconds. -/
axiom tau_2p : ℝ
axiom tau_2p_bar : (⟨1.59e-9, 1.61e-9⟩ : Bar).mem tau_2p

theorem dipole_within_error_bar : (⟨1.59e-9, 1.61e-9⟩ : Bar).mem (1 / A2p) := by
  obtain ⟨h1, h2⟩ := A2p_bounds
  have hp : 0 < A2p := by linarith
  constructor
  · show (1.59e-9 : ℝ) ≤ 1 / A2p
    rw [le_div_iff₀ hp]; norm_num at h2 ⊢; linarith
  · show 1 / A2p ≤ (1.61e-9 : ℝ)
    rw [div_le_iff₀ hp]; norm_num at h1 ⊢; linarith

/-- Classical spiral time `a₀³/(4 r_e² c)`. -/
def tauClassical : ℝ := (5.29177e-11) ^ 3 / (4 * (2.81794e-15) ^ 2 * 299792458)

theorem classical_value : 1.55e-11 < tauClassical ∧ tauClassical < 1.56e-11 := by
  unfold tauClassical; constructor <;> norm_num

theorem classical_outside_error_bar : tauClassical < tau_2p := by
  have h1 := classical_value.2
  have h2 : (1.59e-9 : ℝ) ≤ tau_2p := tau_2p_bar.1
  norm_num at h1 h2 ⊢
  linarith

end

end WikiPhysics.StationaryState
