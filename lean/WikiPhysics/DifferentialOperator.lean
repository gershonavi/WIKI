import WikiPhysics.Basic

/-!
# Differential operator (אופרטור דיפרנציאלי)

A piece of mathematics, so there is no experimental axiom. Checked:
* `commutator`: `D(x f) - x D f = f` for every differentiable `f`;
* `theta_monomial`: `x D xⁿ = n xⁿ`; `exp_eigen`: `D e^{kx} = k e^{kx}`; `shift_rule`: `D (e^{kx} g) = e^{kx} (D + k) g`;
* abstract algebra in any ring with `D x - x D = 1`: `product1`, `product2` (example 1) and `theta_sq` (example 7);
* `ground_state`: `(D + x) e^{-x²/2} = 0`;
* `ex2`, `ex3`: the constant-coefficient examples; `ex4`: the shift of `x²`; `ex5`: the discriminant;
* `dirac`, `dirac_no_numbers`: the square root of the Laplacian exists with matrices and not with real numbers;
* `adjoint_D`: integration by parts on an interval for functions that vanish at the ends.
Not checked: Peetre's theorem, the classification statements, the Sturm–Liouville spectrum.
-/

namespace WikiPhysics.DifferentialOperator

noncomputable section

open Real

theorem commutator (f : ℝ → ℝ) (f' x : ℝ) (hf : HasDerivAt f f' x) :
    HasDerivAt (fun x => x * f x) (f x + x * f') x := by
  have h := (hasDerivAt_id x).mul hf
  convert h using 1
  simp

theorem exp_eigen (k x : ℝ) : HasDerivAt (fun x => exp (k * x)) (k * exp (k * x)) x := by
  have h0 : HasDerivAt (fun x : ℝ => k * x) k x := by simpa using (hasDerivAt_id x).const_mul k
  convert h0.exp using 1; ring

theorem shift_rule (k x : ℝ) (g : ℝ → ℝ) (g' : ℝ) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun x => exp (k * x) * g x) (exp (k * x) * (g' + k * g x)) x := by
  have h := (exp_eigen k x).mul hg
  convert h using 1; ring

theorem theta_monomial (n : ℕ) (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ (n + 1)) ((n + 1) * x ^ n) x ∧
    x * ((n + 1) * x ^ n) = (n + 1) * x ^ (n + 1) := by
  constructor
  · simpa using hasDerivAt_pow (n + 1) x
  · ring

theorem ground_state (x : ℝ) : HasDerivAt (fun x => exp (-(x ^ 2 / 2))) (-x * exp (-(x ^ 2 / 2))) x := by
  have h0 : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-x) x := by
    have h := ((hasDerivAt_pow 2 x).div_const 2).neg
    convert h using 1
    first | (simp; done) | (norm_num; done) | (push_cast; ring)
  convert h0.exp using 1; ring

section ring
variable {A : Type*} [Ring A] (D x : A)

theorem product1 (h : D * x - x * D = 1) : (D + x) * (D - x) = D * D - x * x - 1 := by
  rw [← h]; noncomm_ring

theorem product2 (h : D * x - x * D = 1) : (D - x) * (D + x) = D * D - x * x + 1 := by
  rw [← h]; noncomm_ring

theorem theta_sq (h : D * x - x * D = 1) : x * D * (x * D) = x * x * (D * D) + x * D := by
  have e : D * x = x * D + 1 := by rw [← h]; noncomm_ring
  calc x * D * (x * D) = x * (D * x) * D := by noncomm_ring
    _ = x * (x * D + 1) * D := by rw [e]
    _ = x * x * (D * D) + x * D := by noncomm_ring
end ring

theorem ex2 (k : ℝ) : k ^ 2 - 3 * k + 2 = (k - 1) * (k - 2) := by ring

theorem ex3 : (5 : ℝ) ^ 2 - 3 * 5 + 2 = 12 := by norm_num

theorem ex4 (x : ℝ) : x ^ 2 + 3 * (2 * x) + 3 ^ 2 / 2 * 2 = (x + 3) ^ 2 := by ring

theorem ex5 : (1 * 1 - 2 ^ 2 : ℝ) < 0 := by norm_num

theorem ex7 (t : ℝ) : t * (t - 1) - 2 = (t - 2) * (t + 1) := by ring

/-- a square root of the two-dimensional Laplacian needs matrices -/
theorem dirac : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, 1; 1, 0] = 1 ∧
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, 0; 0, -1] = 1 ∧
    (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, 0; 0, -1] + !![1, 0; 0, -1] * !![0, 1; 1, 0] = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp

/-- no real numbers do it -/
theorem dirac_no_numbers : ¬ ∃ a b : ℝ, a ^ 2 = 1 ∧ b ^ 2 = 1 ∧ a * b + b * a = 0 := by
  rintro ⟨a, b, ha, hb, hab⟩
  have h1 : a * b = 0 := by linarith
  have h2 : (a * b) ^ 2 = 1 := by rw [mul_pow, ha, hb]; norm_num
  rw [h1] at h2; norm_num at h2

theorem adjoint_D (a b : ℝ) (f g f' g' : ℝ → ℝ) (hf : ∀ x ∈ Set.uIcc a b, HasDerivAt f (f' x) x)
    (hg : ∀ x ∈ Set.uIcc a b, HasDerivAt g (g' x) x) (hf' : IntervalIntegrable f' MeasureTheory.volume a b)
    (hg' : IntervalIntegrable g' MeasureTheory.volume a b) (ha : f a = 0) (hb : f b = 0) :
    ∫ x in a..b, f x * g' x = -∫ x in a..b, f' x * g x := by
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hf hg hf' hg', ha, hb]
  ring

end

end WikiPhysics.DifferentialOperator
