import WikiPhysics.Basic

/-!
# Kochen–Specker theorem (משפט קוכן–ספקר)

Checks of the worked examples in the article.

Spin 1 (exact, integer matrices; `X2 = 2 S_x²`, `Y2 = 2 S_y²`, `Z2 = 2 S_z²` in the basis
`|+1⟩, |0⟩, |-1⟩`, with ħ = 1):
* `spin_sum`: `S_x² + S_y² + S_z² = 2·I`;
* `xy_commute`, `xz_commute`, `yz_commute`: the three squares commute;
* `x_proj`, `y_proj`, `z_proj`: each square is a projection, `(S_i²)² = S_i²`;
* `xy_product`: `S_x² S_y² = diag(0, 1, 0)`.

The 18-vector proof in dimension 4 (Cabello–Estebaranz–García-Alcaine type set):
* `bases_orthogonal`: in each of the 9 listed bases the 4 vectors are pairwise orthogonal
  (54 integer dot products, checked by `decide`);
* `bases_from_index`: the bases are exactly the index lists `basisIdx` applied to the
  18 distinct vectors `vs`;
* `each_vector_twice`: each of the 18 indices occurs in exactly two bases;
* `cabello_parity`: there is no integer-valued `c` on the 18 vectors with sum 1 on every
  basis (in particular no noncontextual 0/1 colouring): summing the 9 equations gives
  `2 · (sum of c) = 9`.

Mermin–Peres square:
* `noncontextual_bound`: for every assignment of `±1` to the nine observables,
  `R₁ + R₂ + R₃ + C₁ + C₂ − C₃ ≤ 4` (all 512 assignments, by `decide`).

Experiment (one axiom):
* `chi` with `chi_measured`: Kirchmair et al., Nature 460, 494 (2009), trapped ions,
  `χ = 5.46 ± 0.04` (published bar, as quoted in the article and in `QuantumContextuality`).
* `noncontextual_outside_error_bar`: every noncontextual model (`χ ≤ 4`) lies below the bar.
* `ideal_quantum_above_bar`: the ideal quantum value 6 lies above the bar too; the shortfall
  is attributed to imperfect measurements, which this file does not model.
-/

namespace WikiPhysics.KochenSpeckerTheorem

/-! ## Spin 1 -/

def X2 : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 1; 0, 2, 0; 1, 0, 1]
def Y2 : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, -1; 0, 2, 0; -1, 0, 1]
def Z2 : Matrix (Fin 3) (Fin 3) ℤ := !![2, 0, 0; 0, 0, 0; 0, 0, 2]

theorem spin_sum : X2 + Y2 + Z2 = !![4, 0, 0; 0, 4, 0; 0, 0, 4] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [X2, Y2, Z2]

theorem xy_commute : X2 * Y2 = Y2 * X2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [X2, Y2, Matrix.mul_apply, Fin.sum_univ_three]

theorem xz_commute : X2 * Z2 = Z2 * X2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [X2, Z2, Matrix.mul_apply, Fin.sum_univ_three]

theorem yz_commute : Y2 * Z2 = Z2 * Y2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Y2, Z2, Matrix.mul_apply, Fin.sum_univ_three]

theorem x_proj : X2 * X2 = !![2, 0, 2; 0, 4, 0; 2, 0, 2] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [X2, Matrix.mul_apply, Fin.sum_univ_three]

theorem y_proj : Y2 * Y2 = !![2, 0, -2; 0, 4, 0; -2, 0, 2] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Y2, Matrix.mul_apply, Fin.sum_univ_three]

theorem z_proj : Z2 * Z2 = !![4, 0, 0; 0, 0, 0; 0, 0, 4] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Z2, Matrix.mul_apply, Fin.sum_univ_three]

theorem xy_product : X2 * Y2 = !![0, 0, 0; 0, 4, 0; 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [X2, Y2, Matrix.mul_apply, Fin.sum_univ_three]

/-! ## The 18-vector proof -/

def dot4 (u v : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2.1 * v.2.2.1 + u.2.2.2 * v.2.2.2

def bases : List (List (ℤ × ℤ × ℤ × ℤ)) :=
  [[(0, 0, 0, 1), (0, 0, 1, 0), (1, -1, 0, 0), (1, 1, 0, 0)],
    [(0, 0, 0, 1), (0, 1, -1, 0), (0, 1, 1, 0), (1, 0, 0, 0)],
    [(0, 0, 1, 0), (0, 1, 0, -1), (0, 1, 0, 1), (1, 0, 0, 0)],
    [(0, 0, 1, -1), (1, -1, 0, 0), (1, 1, -1, -1), (1, 1, 1, 1)],
    [(0, 0, 1, -1), (1, -1, -1, -1), (1, -1, 1, 1), (1, 1, 0, 0)],
    [(0, 1, -1, 0), (1, -1, -1, -1), (1, 0, 0, 1), (1, 1, 1, -1)],
    [(0, 1, 1, 0), (1, -1, 1, -1), (1, 0, 0, 1), (1, 1, -1, -1)],
    [(0, 1, 0, -1), (1, -1, 1, -1), (1, 0, -1, 0), (1, 1, 1, 1)],
    [(0, 1, 0, 1), (1, -1, 1, 1), (1, 0, -1, 0), (1, 1, 1, -1)]]

def vs : List (ℤ × ℤ × ℤ × ℤ) :=
  [(0, 0, 0, 1), (0, 0, 1, 0), (1, -1, 0, 0), (1, 1, 0, 0), (0, 1, -1, 0), (0, 1, 1, 0), (1, 0, 0, 0), (0, 1, 0, -1), (0, 1, 0, 1), (0, 0, 1, -1), (1, 1, -1, -1), (1, 1, 1, 1), (1, -1, -1, -1), (1, -1, 1, 1), (1, 0, 0, 1), (1, 1, 1, -1), (1, -1, 1, -1), (1, 0, -1, 0)]

def basisIdx : List (List ℕ) :=
  [[0, 1, 2, 3], [0, 4, 5, 6], [1, 7, 8, 6], [9, 2, 10, 11], [9, 12, 13, 3], [4, 12, 14, 15], [5, 16, 14, 10], [7, 16, 17, 11], [8, 13, 17, 15]]

theorem bases_orthogonal :
    bases.all (fun b => b.all (fun u => b.all (fun v => u == v || dot4 u v == 0))) = true := by
  decide

theorem vs_distinct : vs.Nodup ∧ vs.length = 18 := by decide

theorem bases_from_index : basisIdx.map (fun b => b.map (fun i => vs.getD i (0, 0, 0, 0))) = bases := by
  decide

theorem each_vector_twice :
    (List.range 18).all (fun i => (basisIdx.map (fun b => b.count i)).sum == 2) = true := by
  decide

theorem cabello_parity (c : ℕ → ℤ)
    (h1 : c 0 + c 1 + c 2 + c 3 = 1)
    (h2 : c 0 + c 4 + c 5 + c 6 = 1)
    (h3 : c 1 + c 7 + c 8 + c 6 = 1)
    (h4 : c 9 + c 2 + c 10 + c 11 = 1)
    (h5 : c 9 + c 12 + c 13 + c 3 = 1)
    (h6 : c 4 + c 12 + c 14 + c 15 = 1)
    (h7 : c 5 + c 16 + c 14 + c 10 = 1)
    (h8 : c 7 + c 16 + c 17 + c 11 = 1)
    (h9 : c 8 + c 13 + c 17 + c 15 = 1) : False := by
  omega

/-! ## Mermin–Peres square -/

def s (b : Bool) : ℤ := if b then 1 else -1

/-- Rows `(a b c), (d e f), (g h i)`; columns `(a d g), (b e h), (c f i)`. -/
def chiNC (a b c d e f g h i : Bool) : ℤ :=
  s a * s b * s c + s d * s e * s f + s g * s h * s i
    + s a * s d * s g + s b * s e * s h - s c * s f * s i

theorem noncontextual_bound :
    ∀ a b c d e f g h i : Bool, chiNC a b c d e f g h i ≤ 4 := by
  decide

/-! ## Experiment -/

/-- The measured value of `χ` (Kirchmair et al. 2009). -/
axiom chi : ℝ
/-- Published: `χ = 5.46 ± 0.04`. -/
axiom chi_measured : (pm 5.46 0.04).mem chi

theorem noncontextual_outside_error_bar (x : ℝ) (hx : x ≤ 4) : x < (pm 5.46 0.04).lo := by
  simp only [pm]; linarith

theorem ideal_quantum_above_bar : (pm 5.46 0.04).hi < 6 := by
  simp only [pm]; norm_num

theorem chi_exceeds_noncontextual : 4 < chi := by
  have := chi_measured.1
  simp only [pm] at this
  linarith

end WikiPhysics.KochenSpeckerTheorem
