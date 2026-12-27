import WikiPhysics.Basic

/-!
# Path integral — אינטגרל מסלול

* **Composition of two time slices (exact algebra).**
  - `complete_square`: for `a, b > 0`,
    `(x₁ − xₐ)²/a + (x_b − x₁)²/b = ((a+b)/(ab)) (x₁ − x̄)² + (x_b − xₐ)²/(a+b)` with
    `x̄ = (b xₐ + a x_b)/(a+b)`. This is the step that makes the integral over the intermediate
    point a Gaussian and leaves the free-particle exponent of the total time.
  - `prefactor_compose`: `√(1/(2πa)) · √(1/(2πb)) · √(2π ab/(a+b)) = √(1/(2π(a+b)))`: the
    normalisations of two slices and of the Gaussian integral combine into the normalisation
    of one slice of the total length (Euclidean form; the real-time form is the same with
    `a = iħε/m`).
* **Classical path of the oscillator:** `xcl_boundary`:
  `x(t) = [xₐ sin(ω(T−t)) + x_b sin(ωt)]/sin(ωT)` takes the values `xₐ` at `t = 0` and `x_b`
  at `t = T` (when `sin ωT ≠ 0`); `xcl_ode`: it satisfies `x'' = −ω² x` (two `HasDerivAt`s).
* **Partition function of the oscillator:** `geometric_trace`:
  `e^{−x/2}/(1 − e^{−x}) = 1/(e^{x/2} − e^{−x/2}) = 1/(2 sinh(x/2))`, which identifies the
  Euclidean trace with `Σ e^{−(n+1/2)x}` and so the levels `ħω(n + 1/2)`.
* **Numbers:** a 1 g mass moved 1 cm in 1 s has `S = m d²/(2T) = 5 × 10⁻⁸ J s` and `S/ħ ∈ (4.74, 4.75) × 10²⁶`; an electron
  moved 1 µm in 1 ns has `S = m_e · 5 × 10⁻⁴` and `S/ħ ∈ (4.31, 4.33)` (CODATA bar on `m_e` from `Basic`); the
  Aharonov–Bohm phase of one flux quantum `h/e` is `e (h/e)/ħ = 2π`.
* **No experimental axiom.** The path integral is a reformulation of quantum mechanics that is
  equivalent to the Schrödinger equation; it predicts nothing that the Schrödinger equation
  does not, so there is no measured value that tests it specifically. Not checked: the
  derivation of the Schrödinger equation from the short-time kernel, the stationary-phase
  argument and the lattice numbers of the figure (computed numerically).
-/

namespace WikiPhysics.PathIntegral
open WikiPhysics Real

noncomputable section

theorem complete_square (a b xa xb x1 : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (x1 - xa) ^ 2 / a + (xb - x1) ^ 2 / b
      = (a + b) / (a * b) * (x1 - (b * xa + a * xb) / (a + b)) ^ 2 + (xb - xa) ^ 2 / (a + b) := by
  have hab : 0 < a + b := by linarith
  have hab' : a + b ≠ 0 := hab.ne'
  first | (field_simp; ring) | field_simp

theorem prefactor_compose (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    sqrt (1 / (2 * π * a)) * sqrt (1 / (2 * π * b)) * sqrt (2 * π * a * b / (a + b))
      = sqrt (1 / (2 * π * (a + b))) := by
  have hp := Real.pi_pos
  have hab : 0 < a + b := by linarith
  rw [← sqrt_mul (by positivity), ← sqrt_mul (by positivity)]
  congr 1
  first | (field_simp; ring) | field_simp

def xcl (xa xb ω T t : ℝ) : ℝ := (xa * sin (ω * (T - t)) + xb * sin (ω * t)) / sin (ω * T)

theorem xcl_boundary (xa xb ω T : ℝ) (h : sin (ω * T) ≠ 0) :
    xcl xa xb ω T 0 = xa ∧ xcl xa xb ω T T = xb := by
  unfold xcl
  constructor
  · simp only [sub_zero, mul_zero, sin_zero, mul_zero, add_zero]
    field_simp
  · simp only [sub_self, mul_zero, sin_zero, zero_add]
    field_simp

theorem xcl_ode (xa xb ω T t : ℝ) :
    HasDerivAt (fun t => (xa * (-ω * cos (ω * (T - t))) + xb * (ω * cos (ω * t))) / sin (ω * T))
      (-(ω ^ 2) * xcl xa xb ω T t) t := by
  have h1 : HasDerivAt (fun t => ω * (T - t)) (-ω) t := by
    have := ((hasDerivAt_id t).const_sub T).const_mul ω
    convert this using 1; simp
  have h2 : HasDerivAt (fun t => ω * t) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have h3 := ((h1.cos).const_mul (-ω)).const_mul xa
  have h4 := ((h2.cos).const_mul ω).const_mul xb
  have h5 := (h3.add h4).div_const (sin (ω * T))
  convert h5 using 1
  unfold xcl
  ring

theorem geometric_trace (x : ℝ) (hx : 0 < x) :
    exp (-(x / 2)) / (1 - exp (-x)) = 1 / (exp (x / 2) - exp (-(x / 2))) := by
  have e1 : exp (-x) = exp (-(x / 2)) * exp (-(x / 2)) := by
    rw [← exp_add]; ring_nf
  have e2 : exp (x / 2) * exp (-(x / 2)) = 1 := by rw [← exp_add]; simp
  have hlt : exp (-x) < 1 := by
    have := exp_lt_exp.mpr (show -x < 0 by linarith)
    simpa using this
  have hpos : 0 < exp (-(x / 2)) := exp_pos _
  have hgt : exp (-(x / 2)) < exp (x / 2) := exp_lt_exp.mpr (by linarith)
  have d1 : 1 - exp (-x) ≠ 0 := by linarith
  have d2 : exp (x / 2) - exp (-(x / 2)) ≠ 0 := by linarith
  rw [div_eq_div_iff d1 d2]
  rw [e1]
  nlinarith [e2]

def hbar : ℝ := h / (2 * π)

lemma hbar_bounds : (1.0545e-34 : ℝ) < hbar ∧ hbar < 1.0547e-34 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp := Real.pi_pos
  unfold hbar h
  constructor
  · rw [lt_div_iff₀ (by positivity)]; linarith
  · rw [div_lt_iff₀ (by positivity)]; linarith

theorem macroscopic_action_value : (1e-3 : ℝ) * (1e-2) ^ 2 / (2 * 1) = 5e-8 := by norm_num

theorem macroscopic_action : (4.74e26 : ℝ) < 5e-8 / hbar ∧ 5e-8 / hbar < 4.75e26 := by
  obtain ⟨h1, h2⟩ := hbar_bounds
  have hp : 0 < hbar := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; linarith

theorem electron_action_value : (1e-6 : ℝ) ^ 2 / (2 * 1e-9) = 5e-4 := by norm_num

theorem electron_action : (4.31 : ℝ) < m_e * 5e-4 / hbar ∧ m_e * 5e-4 / hbar < 4.33 := by
  obtain ⟨h1, h2⟩ := hbar_bounds
  obtain ⟨m1, m2⟩ := m_e_bar
  have hp : 0 < hbar := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; linarith

theorem aharonov_bohm_flux_quantum : e * (h / e) / hbar = 2 * π := by
  unfold hbar h e
  have hp := Real.pi_pos
  first | (field_simp; ring) | field_simp

end

end WikiPhysics.PathIntegral
