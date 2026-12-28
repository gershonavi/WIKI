import WikiPhysics.Basic

/-!
# The spin Hall effect (אפקט הול הספיני)

* `no_charge`, `spin_current`: two opposite transverse currents carry spin but no charge;
* `film_first`, `film_second`: `μ(y) = g λ (sinh(y/λ) − tanh(t/λ) cosh(y/λ))` solves `μ'' = μ/λ²`;
  `film_top`: `μ(t) = 0`; `film_bottom`: `μ'(0) = g`; `film_slope`: `μ'(t) = g / cosh(t/λ)`, hence the factor `1 − sech(t/λ)`;
* `platinum_splitting`, `polarisation`, `gain`: worked numbers.

Data (axioms, published errors): the spin Hall angle of Pt, 0.068 ± 0.005 (arXiv:1111.3702), and three measurements of
|θ| for β-Ta, 0.15 ± 0.03, 0.12 ± 0.03, 0.12 ± 0.04 (arXiv:1203.2875).
`tantalum_within_error_bar`: 0.13 lies in all three bars; `tantalum_above_platinum`: the first two exceed platinum at one error bar.
(The third reaches down to 0.08, still above 0.073.)

Not checked: the diffusion equation itself (a model), the mechanisms, the sign.
-/

namespace WikiPhysics.SpinHallEffect

noncomputable section

open Real

theorem no_charge (θ j : ℝ) : 1 / 2 * θ * j + -(1 / 2 * θ * j) = 0 := by ring
theorem spin_current (θ j : ℝ) : 1 / 2 * θ * j - -(1 / 2 * θ * j) = θ * j := by ring

/-- in the variable `s = y/λ`, amplitude `A = g λ`, `T = tanh(t/λ)` -/
theorem film_first (A T s : ℝ) :
    HasDerivAt (fun s => A * (sinh s - T * cosh s)) (A * (cosh s - T * sinh s)) s :=
  ((hasDerivAt_sinh s).sub ((hasDerivAt_cosh s).const_mul T)).const_mul A

theorem film_second (A T s : ℝ) :
    HasDerivAt (fun s => A * (cosh s - T * sinh s)) (A * (sinh s - T * cosh s)) s :=
  ((hasDerivAt_cosh s).sub ((hasDerivAt_sinh s).const_mul T)).const_mul A

theorem film_top (A s : ℝ) : A * (sinh s - sinh s / cosh s * cosh s) = 0 := by
  rw [div_mul_cancel₀ _ (cosh_pos s).ne']; ring

theorem film_bottom (A T : ℝ) : A * (cosh 0 - T * sinh 0) = A := by simp

theorem film_slope (A s : ℝ) : A * (cosh s - sinh s / cosh s * sinh s) = A / cosh s := by
  have h := (cosh_pos s).ne'
  have e : cosh s ^ 2 - sinh s ^ 2 = 1 := cosh_sq_sub_sinh_sq s
  have k : cosh s - sinh s / cosh s * sinh s = (cosh s ^ 2 - sinh s ^ 2) / cosh s := by
    rw [sub_div, sq, mul_div_assoc, div_self h, mul_one]
    ring
  rw [k, e]; ring

/-- eV: `2 θ E λ` -/
theorem platinum_splitting : (3.8e-6 : ℝ) < 2 * 0.068 * (1e11 / 5e6) * 1.4e-9 ∧
    (2 * 0.068 * (1e11 / 5e6) * 1.4e-9 : ℝ) < 3.9e-6 := by constructor <;> norm_num

theorem polarisation : (3.3e-4 : ℝ) < 10 / 30000 ∧ (10 / 30000 : ℝ) < 3.4e-4 := by constructor <;> norm_num

theorem gain : (1.9 : ℝ) < 0.12 * (100 / 6.2) ∧ (0.12 * (100 / 6.2) : ℝ) < 1.95 := by constructor <;> norm_num

axiom θPt : ℝ
axiom θPt_bar : (pm 0.068 0.005).mem θPt
axiom θTa1 : ℝ
axiom θTa1_bar : (pm 0.15 0.03).mem θTa1
axiom θTa2 : ℝ
axiom θTa2_bar : (pm 0.12 0.03).mem θTa2

theorem tantalum_within_error_bar :
    (pm 0.15 0.03).mem 0.13 ∧ (pm 0.12 0.03).mem 0.13 ∧ (pm 0.12 0.04).mem 0.13 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · show (0.15 : ℝ) - 0.03 ≤ 0.13
    norm_num
  · show (0.13 : ℝ) ≤ 0.15 + 0.03
    norm_num
  · show (0.12 : ℝ) - 0.03 ≤ 0.13
    norm_num
  · show (0.13 : ℝ) ≤ 0.12 + 0.03
    norm_num
  · show (0.12 : ℝ) - 0.04 ≤ 0.13
    norm_num
  · show (0.13 : ℝ) ≤ 0.12 + 0.04
    norm_num

theorem tantalum_above_platinum : θPt < θTa1 ∧ θPt < θTa2 := by
  have h : θPt ≤ (0.068 : ℝ) + 0.005 := θPt_bar.2
  have h1 : (0.15 : ℝ) - 0.03 ≤ θTa1 := θTa1_bar.1
  have h2 : (0.12 : ℝ) - 0.03 ≤ θTa2 := θTa2_bar.1
  norm_num at h h1 h2
  constructor <;> linarith

end

end WikiPhysics.SpinHallEffect
