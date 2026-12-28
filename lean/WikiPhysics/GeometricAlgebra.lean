import WikiPhysics.Basic

/-!
# Geometric algebra (אלגברה גאומטרית)

The algebra of the plane is built explicitly on four real components (scalar, `e₁`, `e₂`, `e₁₂`), and rotors in space are
taken as real quaternions.

Exact statements:
* `G2.mul_assoc'`, `vec_sq`: the product is associative and the square of a vector is its squared length;
* `vec_mul`: `ab = a·b + (a₁b₂ - a₂b₁) e₁₂`; `anticommute`, `I_sq`: `e₁e₂ = -e₂e₁`, `e₁₂² = -1`;
* `inverse_vector`: `v · (v/|v|²) = 1`;
* `reflection`: `-n v n` for a unit `n` reverses the component along `n` and keeps the perpendicular one;
* `rotor`: sandwiching with `c - s e₁₂` rotates by the doubled angle, `(c² - s², 2cs)`;
* `quarter_turns`: quarter turns about `x` and then `z` compose to `(1 + i + j + k)/2`: a turn by 120° about `(1,1,1)`;
* `field_square`: `(E + iB)² = E² - B² + 2i E·B`.

Experiment (one axiom):
* `period` with `period_bar`: rotation angle that restores a neutron's state, `704° ± 38°` (Rauch et al. 1975; the bar is
  **published**).
* `rotor_within_error_bar`: `720°` is inside; `vector_outside_error_bar`: `360°` is excluded.

Not checked here: the general construction in `n` dimensions, conformal and projective models, Maxwell's equation.
-/

namespace WikiPhysics.GeometricAlgebra

noncomputable section

/-- multivector of the plane: `s + x e₁ + y e₂ + b e₁₂`. -/
@[ext] structure G2 where
  s : ℝ
  x : ℝ
  y : ℝ
  b : ℝ

def G2.mul (p q : G2) : G2 :=
  ⟨p.s * q.s + p.x * q.x + p.y * q.y - p.b * q.b,
   p.s * q.x + p.x * q.s - p.y * q.b + p.b * q.y,
   p.s * q.y + p.y * q.s + p.x * q.b - p.b * q.x,
   p.s * q.b + p.b * q.s + p.x * q.y - p.y * q.x⟩

def vec (x y : ℝ) : G2 := ⟨0, x, y, 0⟩

theorem G2.mul_assoc' (p q r : G2) : (p.mul q).mul r = p.mul (q.mul r) := by
  ext <;> simp only [G2.mul] <;> ring

theorem vec_sq (x y : ℝ) : (vec x y).mul (vec x y) = ⟨x ^ 2 + y ^ 2, 0, 0, 0⟩ := by
  ext <;> simp only [G2.mul, vec] <;> ring

theorem vec_mul (x y u v : ℝ) : (vec x y).mul (vec u v) = ⟨x * u + y * v, 0, 0, x * v - y * u⟩ := by
  ext <;> simp only [G2.mul, vec] <;> ring

theorem anticommute : (vec 1 0).mul (vec 0 1) = ⟨0, 0, 0, 1⟩ ∧ (vec 0 1).mul (vec 1 0) = ⟨0, 0, 0, -1⟩ := by
  constructor <;> ext <;> simp [G2.mul, vec]

theorem I_sq : G2.mul ⟨0, 0, 0, 1⟩ ⟨0, 0, 0, 1⟩ = ⟨-1, 0, 0, 0⟩ := by
  ext <;> simp [G2.mul]

theorem worked_product : (vec 3 1).mul (vec 1 2) = ⟨5, 0, 0, 5⟩ ∧ (vec 1 2).mul (vec 3 1) = ⟨5, 0, 0, -5⟩ := by
  constructor <;> ext <;> simp only [G2.mul, vec] <;> norm_num

theorem inverse_vector (x y : ℝ) (h : x ^ 2 + y ^ 2 ≠ 0) :
    (vec x y).mul (vec (x / (x ^ 2 + y ^ 2)) (y / (x ^ 2 + y ^ 2))) = ⟨1, 0, 0, 0⟩ := by
  ext <;> simp only [G2.mul, vec] <;> field_simp <;> ring

/-- `-n v n` with `n = (c, s)`, `c² + s² = 1`: the vector minus twice its projection on `n`. -/
theorem reflection (c s x y : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    G2.mul ⟨-1, 0, 0, 0⟩ (((vec c s).mul (vec x y)).mul (vec c s))
      = vec (x - 2 * (c * x + s * y) * c) (y - 2 * (c * x + s * y) * s) := by
  ext
  · simp only [G2.mul, vec]; ring
  · simp only [G2.mul, vec]; linear_combination x * h
  · simp only [G2.mul, vec]; linear_combination y * h
  · simp only [G2.mul, vec]; ring

/-- the rotor `c - s e₁₂` turns `(x, y)` by twice the angle of `(c, s)`. -/
theorem rotor (c s x y : ℝ) :
    (G2.mul ⟨c, 0, 0, -s⟩ (vec x y)).mul ⟨c, 0, 0, s⟩
      = vec ((c ^ 2 - s ^ 2) * x - 2 * c * s * y) (2 * c * s * x + (c ^ 2 - s ^ 2) * y) := by
  ext <;> simp only [G2.mul, vec] <;> ring

/-! ## Rotors in space -/

theorem quarter_turns : (⟨1, 0, 0, 1⟩ : Quaternion ℝ) * ⟨1, 1, 0, 0⟩ = ⟨1, 1, 1, 1⟩ := by
  ext <;> simp

/-- normalisation: each quarter turn carries `1/√2`, so the scalar part is `1/2 = cos 60°`. -/
theorem third_turn : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three

/-! ## Electromagnetic field -/

theorem field_square (E₁ E₂ E₃ B₁ B₂ B₃ : ℝ) :
    ((E₁ : ℂ) + Complex.I * B₁) ^ 2 + (E₂ + Complex.I * B₂) ^ 2 + (E₃ + Complex.I * B₃) ^ 2
      = (E₁ ^ 2 + E₂ ^ 2 + E₃ ^ 2 - (B₁ ^ 2 + B₂ ^ 2 + B₃ ^ 2)) + 2 * Complex.I * (E₁ * B₁ + E₂ * B₂ + E₃ * B₃) := by
  linear_combination ((B₁ : ℂ) ^ 2 + B₂ ^ 2 + B₃ ^ 2) * Complex.I_sq

/-! ## Experiment (degrees) -/

axiom period : ℝ
axiom period_bar : (pm 704 38).mem period

theorem rotor_within_error_bar : (pm 704 38).mem 720 := by
  constructor
  · show (704 - 38 : ℝ) ≤ 720; norm_num
  · show (720 : ℝ) ≤ 704 + 38; norm_num

theorem vector_outside_error_bar : 360 < period := by
  have h : (704 - 38 : ℝ) ≤ period := period_bar.1
  linarith

end

end WikiPhysics.GeometricAlgebra
