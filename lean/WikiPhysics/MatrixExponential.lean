import Mathlib

/-!
# Matrix exponential (אקספוננט של מטריצה)

**No experimental axiom.** The matrix exponential is pure mathematics; the article quotes no
measured quantity. The file checks the matrix algebra on which every closed form of the
article rests, and the worked numbers.

* **Nilpotent and involutive generators** (the series terminates or splits into cosh/sinh,
  cos/sin): `nil_sq` (`N² = 0`), `rot_sq` (`G² = −I`), `swap_sq` (`J² = I`),
  `crit_sq` (`(A + I)² = 0` for critical damping), `osc_sq` (`A² = −ω² I` for the oscillator),
  `traceless_sq` (Cayley–Hamilton for a traceless 2×2 matrix, `B² = (p² + qr) I`),
  `rodrigues_cube` (`K³ = −K` for the generator of rotations about `z`) and
  `rodrigues_quarter` (`I + K + K²` is the 90° rotation).
* **Non-commuting example**: `eX_eY` (`e^X e^Y = [[2,1],[1,1]]`), `commutator`
  (`[X, Y] = diag(1, −1)`), `trotter_half` and `trotter_two` (the Lie–Trotter product with
  `n = 2` is `[[29/16, 9/8],[9/8, 5/4]]`).
* **Diagonalisation**: `diag_example` (`P diag(a, b) P⁻¹` for `A = [[2,1],[1,2]]`),
  `sylvester_check` (`e² cosh 1 = (e³ + e)/2`) and the bounds `entry_bounds`
  (`11.40 < (e³ + e)/2 < 11.41`).
* **Determinant**: `det_upper` (`det [[eᵃ, c],[0, eᵇ]] = e^(a+b)`), `det_osc`
  (`det e^(At) = 1` for the oscillator).
* **Resolvent**: `laplace_osc` (`(sI − A)·adj = (s² + ω²) I`).
* **Critical damping**: `crit_value` (`e^(−1)(1 + 1) = 2/e`) and `crit_bounds`.
* **Not checked**: convergence of the series, the general `det e^A = e^(tr A)`, the
  Lie product formula and BCH as limits, Golden–Thompson and the figure.
-/

namespace WikiPhysics.MatrixExponential

noncomputable section

macro "mat_tac" : tactic => `(tactic| first
  | (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]; done)
  | (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring; done)
  | (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;> norm_num; done)
  | (simp [Matrix.mul_fin_two]; done)
  | (simp [Matrix.mul_fin_two] <;> ring_nf; done))

abbrev M2 := Matrix (Fin 2) (Fin 2) ℝ
abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ

/-- `N = [[0,1],[0,0]]` squares to zero, so `e^N = I + N`. -/
theorem nil_sq : (!![0, 1; 0, 0] : M2) * !![0, 1; 0, 0] = !![0, 0; 0, 0] := by mat_tac

/-- The plane rotation generator `G = [[0,−1],[1,0]]` squares to `−I`. -/
theorem rot_sq : (!![0, -1; 1, 0] : M2) * !![0, -1; 1, 0] = !![-1, 0; 0, -1] := by mat_tac

/-- `J = X + Y = [[0,1],[1,0]]` squares to `I`, so `e^J = cosh 1 · I + sinh 1 · J`. -/
theorem swap_sq : (!![0, 1; 1, 0] : M2) * !![0, 1; 1, 0] = !![1, 0; 0, 1] := by mat_tac

/-- Critical damping, `A = [[0,1],[−1,−2]]`: `A + I = [[1,1],[−1,−1]]` squares to zero. -/
theorem crit_sq : (!![1, 1; -1, -1] : M2) * !![1, 1; -1, -1] = !![0, 0; 0, 0] := by mat_tac

/-- Harmonic oscillator generator: `[[0,1],[−ω²,0]]² = −ω² I`. -/
theorem osc_sq (ω : ℝ) :
    (!![0, 1; -ω ^ 2, 0] : M2) * !![0, 1; -ω ^ 2, 0] = !![-ω ^ 2, 0; 0, -ω ^ 2] := by mat_tac

/-- Cayley–Hamilton for a traceless 2×2 matrix: `B² = −det(B) I = (p² + qr) I`. -/
theorem traceless_sq (p q r : ℝ) :
    (!![p, q; r, -p] : M2) * !![p, q; r, -p] = !![p ^ 2 + q * r, 0; 0, p ^ 2 + q * r] := by
  mat_tac

/-- Rodrigues: the generator of rotations about `z` satisfies `K³ = −K`. -/
theorem rodrigues_cube :
    (!![0, -1, 0; 1, 0, 0; 0, 0, 0] : M3) * !![0, -1, 0; 1, 0, 0; 0, 0, 0]
      * !![0, -1, 0; 1, 0, 0; 0, 0, 0] = !![0, 1, 0; -1, 0, 0; 0, 0, 0] := by mat_tac

/-- `e^((π/2)K) = I + sin(π/2) K + (1 − cos(π/2)) K² = I + K + K²` is the quarter turn. -/
theorem rodrigues_quarter :
    (!![1, 0, 0; 0, 1, 0; 0, 0, 1] : M3) + !![0, -1, 0; 1, 0, 0; 0, 0, 0]
      + !![0, -1, 0; 1, 0, 0; 0, 0, 0] * !![0, -1, 0; 1, 0, 0; 0, 0, 0]
      = !![0, -1, 0; 1, 0, 0; 0, 0, 1] := by mat_tac

/-- `e^X e^Y = (I + X)(I + Y) = [[2,1],[1,1]]` for `X = [[0,1],[0,0]]`, `Y = Xᵀ`. -/
theorem eX_eY : (!![1, 1; 0, 1] : M2) * !![1, 0; 1, 1] = !![2, 1; 1, 1] := by mat_tac

/-- `XY = diag(1,0)` and `YX = diag(0,1)`, so `[X, Y] = diag(1, −1) ≠ 0`. -/
theorem commutator :
    (!![0, 1; 0, 0] : M2) * !![0, 0; 1, 0] - !![0, 0; 1, 0] * !![0, 1; 0, 0]
      = !![1, 0; 0, -1] := by mat_tac

/-- Lie–Trotter with `n = 2`: `e^(X/2) e^(Y/2) = [[5/4, 1/2],[1/2, 1]]`. -/
theorem trotter_half :
    (!![1, 1 / 2; 0, 1] : M2) * !![1, 0; 1 / 2, 1] = !![5 / 4, 1 / 2; 1 / 2, 1] := by mat_tac

/-- … and its square is `[[29/16, 9/8],[9/8, 5/4]] = [[1.8125, 1.125],[1.125, 1.25]]`. -/
theorem trotter_two :
    (!![5 / 4, 1 / 2; 1 / 2, 1] : M2) * !![5 / 4, 1 / 2; 1 / 2, 1]
      = !![29 / 16, 9 / 8; 9 / 8, 5 / 4] := by mat_tac

/-- Diagonalisation of `A = [[2,1],[1,2]]`: `P diag(a, b) P⁻¹` with `P = [[1,1],[1,−1]]`,
`P⁻¹ = P/2`; with `a = e³`, `b = e` this is `e^A`. -/
theorem diag_example (a b : ℝ) :
    (!![1, 1; 1, -1] : M2) * !![a, 0; 0, b] * !![1 / 2, 1 / 2; 1 / 2, -1 / 2]
      = !![(a + b) / 2, (a - b) / 2; (a - b) / 2, (a + b) / 2] := by mat_tac

/-- The same matrix from the Sylvester (cosh/sinh) formula: `e² cosh 1 = (e³ + e)/2`. -/
theorem sylvester_check : Real.exp 2 * Real.cosh 1 = (Real.exp 3 + Real.exp 1) / 2 := by
  have h1 : Real.exp 3 = Real.exp 2 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h2 : Real.exp 1 = Real.exp 2 * Real.exp (-1) := by rw [← Real.exp_add]; norm_num
  rw [Real.cosh_eq, h1, h2]; ring

/-- `11.40 < (e³ + e)/2 < 11.41` (the article quotes 11.402). -/
theorem entry_bounds :
    (11.40 : ℝ) < (Real.exp 1 ^ 3 + Real.exp 1) / 2 ∧
      (Real.exp 1 ^ 3 + Real.exp 1) / 2 < (11.41 : ℝ) := by
  have hl := Real.exp_one_gt_d9
  have hu := Real.exp_one_lt_d9
  have h0 : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have e2l : (7.38905 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
  have e2u : Real.exp 1 * Real.exp 1 < (7.38906 : ℝ) := by nlinarith
  have e3l : (20.0855 : ℝ) < Real.exp 1 * Real.exp 1 * Real.exp 1 := by nlinarith
  have e3u : Real.exp 1 * Real.exp 1 * Real.exp 1 < (20.0856 : ℝ) := by nlinarith
  have hp : Real.exp 1 ^ 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by ring
  rw [hp]
  constructor <;> linarith

/-- Upper triangular case of `det e^A = e^(tr A)`: `det [[eᵃ, c],[0, eᵇ]] = e^(a+b)`. -/
theorem det_upper (a b c : ℝ) :
    Matrix.det (!![Real.exp a, c; 0, Real.exp b] : M2) = Real.exp (a + b) := by
  rw [Matrix.det_fin_two_of, Real.exp_add]; ring

/-- The oscillator propagator has determinant 1 (`tr A = 0`): phase-space area is kept. -/
theorem det_osc (ω t : ℝ) (hω : ω ≠ 0) :
    Matrix.det (!![Real.cos (ω * t), Real.sin (ω * t) / ω;
      -ω * Real.sin (ω * t), Real.cos (ω * t)] : M2) = 1 := by
  rw [Matrix.det_fin_two_of]
  have h := Real.sin_sq_add_cos_sq (ω * t)
  have hs : Real.sin (ω * t) / ω * (-ω * Real.sin (ω * t)) = -(Real.sin (ω * t)) ^ 2 := by
    have hw : ω / ω = 1 := div_self hω
    calc Real.sin (ω * t) / ω * (-ω * Real.sin (ω * t))
        = -(Real.sin (ω * t)) ^ 2 * (ω / ω) := by ring
      _ = -(Real.sin (ω * t)) ^ 2 := by rw [hw]; ring
  rw [hs]
  linear_combination h

/-- Resolvent of the oscillator: `(sI − A)·[[s,1],[−ω²,s]] = (s² + ω²) I`, so
`(sI − A)⁻¹ = [[s,1],[−ω²,s]] / (s² + ω²)`. -/
theorem laplace_osc (s ω : ℝ) :
    (!![s, -1; ω ^ 2, s] : M2) * !![s, 1; -ω ^ 2, s]
      = !![s ^ 2 + ω ^ 2, 0; 0, s ^ 2 + ω ^ 2] := by mat_tac

/-- Critical damping, `x(t) = e^(−t)(1 + t)`: at `t = 1`, `x = 2/e`. -/
theorem crit_value : Real.exp (-1) * (1 + 1) = 2 / Real.exp 1 := by
  rw [Real.exp_neg]; ring

/-- `0.7357 < 2/e < 0.7358`. -/
theorem crit_bounds : (0.7357 : ℝ) < 2 / Real.exp 1 ∧ 2 / Real.exp 1 < (0.7358 : ℝ) := by
  have hl := Real.exp_one_gt_d9
  have hu := Real.exp_one_lt_d9
  have h0 : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hy : 2 / Real.exp 1 * Real.exp 1 = 2 := div_mul_cancel₀ 2 (ne_of_gt h0)
  generalize 2 / Real.exp 1 = y at hy ⊢
  constructor <;> nlinarith

end

end WikiPhysics.MatrixExponential
