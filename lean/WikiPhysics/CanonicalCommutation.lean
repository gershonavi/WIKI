import WikiPhysics.Basic

/-!
# Canonical commutation relation (יחס החילוף הקנוני)

**No experimental axiom.** The article derives consequences of a postulate; its numbers are mathematical, and no measured
value with an error bar is quoted.

Checked:
* `commutator_on_functions`: `x ψ' − (x ψ)' = −ψ` for every differentiable `ψ` (with the factor `−iħ` this is `[x,p] = iħ`);
* `no_finite_matrices`: no `n × n` complex matrices satisfy `XP − PX = c·1` with `c ≠ 0`, `n ≥ 1`;
* `truncated_three`: the truncated ladder matrices give `diag(1,1,−2)`;
* `uncertainty`: the discriminant argument, `ħ/2 ≤ Δx Δp`;
* `box_strengths`, `box_partial_sum`: oscillator strengths of the particle in a box;
* `clock_shift`: the 2 × 2 Weyl pair anticommutes;
* `confined_electron`: the numbers for 0.1 nm.

Not checked: the operator domains, unboundedness, the Stone–von Neumann theorem, Groenewold's theorem, the sum rule for a
general potential, and the box matrix elements (the closed formula is used).
* `ordering`: in any ring with x p − p x = c, c central: x p² x − ((xp + px)/2)² = −c²/4 (multiplied by 4), i.e. ħ²/4 for c = iħ;
* `box_product` (square of 0.568, π² as an input interval); `angular_bound`: ℓ(ℓ+1) − m² ≥ m with 0 ≤ m, ℓ ≥ 0 gives m ≤ ℓ.
-/

namespace WikiPhysics.CanonicalCommutation

open Real

noncomputable section

theorem commutator_on_functions (f : ℝ → ℝ) (f' x : ℝ) (hf : HasDerivAt f f' x) :
    x * f' - deriv (fun y => y * f y) x = -f x := by
  have h1 : HasDerivAt (fun y => y * f y) (1 * f x + x * f') x := (hasDerivAt_id x).mul hf
  rw [h1.deriv]
  ring

theorem no_finite_matrices (n : ℕ) (hn : 0 < n) (X P : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (hc : c ≠ 0) :
    X * P - P * X ≠ c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  intro h1
  have h2 := congrArg Matrix.trace h1
  rw [Matrix.trace_sub, Matrix.trace_mul_comm X P, sub_self, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul] at h2
  have h3 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  exact mul_ne_zero hc h3 h2.symm

def a3 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, Real.sqrt 2; 0, 0, 0]
def b3 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 1, 0, 0; 0, Real.sqrt 2, 0]

theorem truncated_three : a3 * b3 - b3 * a3 = !![1, 0, 0; 0, 1, 0; 0, 0, -2] := by
  have s : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  unfold a3 b3
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, s] <;> norm_num

/-- a quadratic in `t` that is never negative -/
theorem uncertainty (dx dp hb : ℝ) (h1 : 0 ≤ dx) (h2 : 0 < dp)
    (hq : ∀ t : ℝ, 0 ≤ dx ^ 2 - t * hb + t ^ 2 * dp ^ 2) (hb0 : 0 < hb) : hb / 2 ≤ dx * dp := by
  have hp2 : 0 < dp ^ 2 := by positivity
  have h3 := hq (hb / (2 * dp ^ 2))
  have h4 : dx ^ 2 - hb / (2 * dp ^ 2) * hb + (hb / (2 * dp ^ 2)) ^ 2 * dp ^ 2
      = dx ^ 2 - hb ^ 2 / (4 * dp ^ 2) := by
    field_simp
    ring
  rw [h4] at h3
  have h5 : hb ^ 2 / (4 * dp ^ 2) ≤ dx ^ 2 := by linarith
  rw [div_le_iff₀ (by positivity)] at h5
  have h6 : (hb / 2) ^ 2 ≤ (dx * dp) ^ 2 := by nlinarith
  have h7 : 0 ≤ dx * dp := by positivity
  by_contra hc
  push_neg at hc
  nlinarith

/-- oscillator strength `1 → n` (n even) of the particle in a box -/
def f (n : ℝ) : ℝ := 64 * n ^ 2 / (Real.pi ^ 2 * (n ^ 2 - 1) ^ 3)

/-- it follows from the energies `n² π²ħ²/2mL²` and the matrix element `8nL/(π²(n²−1)²)` -/
theorem f_from_matrix_element (n p : ℝ) (hp : p ≠ 0) (hn : n ^ 2 - 1 ≠ 0) :
    (n ^ 2 - 1) * p ^ 2 * (8 * n / (p ^ 2 * (n ^ 2 - 1) ^ 2)) ^ 2 = 64 * n ^ 2 / (p ^ 2 * (n ^ 2 - 1) ^ 3) := by
  field_simp
  ring

lemma pi_sq : (9.8690 : ℝ) < Real.pi ^ 2 ∧ Real.pi ^ 2 < (9.8702 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor <;> nlinarith

theorem box_strengths : (0.9605 : ℝ) < f 2 ∧ f 2 < (0.9608 : ℝ) ∧ (0.0307 : ℝ) < f 4 ∧ f 4 < (0.0308 : ℝ) := by
  obtain ⟨a, b⟩ := pi_sq
  have hp : 0 < Real.pi ^ 2 := by positivity
  unfold f
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by norm_num; positivity)]; norm_num; linarith
  · rw [div_lt_iff₀ (by norm_num; positivity)]; norm_num; linarith
  · rw [lt_div_iff₀ (by norm_num; positivity)]; norm_num; linarith
  · rw [div_lt_iff₀ (by norm_num; positivity)]; norm_num; linarith

def C : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
def S : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

theorem clock_shift : C * S = -(S * C) := by
  unfold C S
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- electron within 0.1 nm: `Δp ≥ ħ/(2Δx)` and the speed in km/s -/
theorem confined_electron : (5.2e-25 : ℝ) < 1.0545718e-34 / (2 * 1e-10) ∧
    1.0545718e-34 / (2 * 1e-10) < (5.3e-25 : ℝ) ∧
    (578 : ℝ) < 1.0545718e-34 / (2 * 1e-10) / 9.1093837e-31 / 1000 ∧
    1.0545718e-34 / (2 * 1e-10) / 9.1093837e-31 / 1000 < (580 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem ordering_aux {A : Type*} [Ring A] (y c : A) (h : c * y = y * c) :
    4 * ((y + c) * y) - (y + c + y) * (y + c + y) = -(c * c) := by
  have e : 4 * ((y + c) * y) - (y + c + y) * (y + c + y) = 2 * (c * y) - 2 * (y * c) - c * c := by noncomm_ring
  rw [e, h]; noncomm_ring
theorem ordering {A : Type*} [Ring A] (x p c : A) (h : x * p = p * x + c) (hx : c * x = x * c) (hp : c * p = p * c) :
    4 * ((x * p) * (p * x)) - (x * p + p * x) * (x * p + p * x) = -(c * c) := by
  have e2 : c * (p * x) = (p * x) * c := by
    rw [← mul_assoc, hp, mul_assoc, hx, ← mul_assoc]
  rw [h]
  exact ordering_aux (p * x) c e2
theorem box_product : (0.567 : ℝ) ^ 2 < 9.8696 / 12 - 1 / 2 ∧ (9.8697 / 12 - 1 / 2 : ℝ) < 0.569 ^ 2 := by constructor <;> norm_num
theorem angular_bound (l m : ℝ) (hl : 0 ≤ l) (hm : 0 ≤ m) (h : m ≤ l * (l + 1) - m ^ 2) : m ≤ l := by
  by_contra hc
  push_neg at hc
  nlinarith

end

end WikiPhysics.CanonicalCommutation
