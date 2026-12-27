import WikiPhysics.Basic

/-!
# Vector calculus (חשבון וקטורי)

Checks of the worked examples of the article. This is pure mathematics:
**no experimental axiom** (there is no measured quantity in the article).

* **Algebra**: for `a = (1,2,3)`, `b = (4,5,6)`: `a·b = 32`, `a×b = (−3, 6, −3)`,
  `(a×b)·a = (a×b)·b = 0`, and Lagrange's identity `|a×b|² = |a|²|b|² − (a·b)²`
  (`54 = 14·77 − 32²`); the general identities `a×(b×c) = b(a·c) − c(a·b)` (BAC–CAB),
  the cyclic symmetry of the triple product and Lagrange's identity are proved by `ring`
  for arbitrary real components.
* **Gradient**: for `f = x²y + yz` at `(1,2,3)` the three partial derivatives `4, 4, 2` are proved
  as `HasDerivAt` statements of the one-variable restrictions; `|∇f| = 6` and the directional
  derivative along `(2,1,2)/3` is `16/3`.
* **Second-derivative identities**: `curl (grad f) = 0` and `div (curl F) = 0`, as algebraic
  consequences of the symmetry of mixed partial derivatives (Schwarz/Clairaut), which is taken
  as a hypothesis.
* **Rigid rotation**: `v = ω × r` has `curl v = 2ω` (coefficient bookkeeping of a linear field).
* **Integral theorems on examples**: the unit cube with `F = (xy, yz, zx)` (volume integral of
  `div F = x+y+z` and the outward flux are both `3/2`, using `∫₀¹ x dx = 1/2`); the sphere with
  `F = r` (`3 · (4/3)πR³ = R · 4πR²`); the circle with `F = (−y, x)`
  (circulation `∫₀^{2π} R² dt = 2πR²` equals `∫ curl = 2 · πR²`).
-/

namespace WikiPhysics.VectorCalculus

open Real

/-- dot product -/
def dot (a1 a2 a3 b1 b2 b3 : ℝ) : ℝ := a1 * b1 + a2 * b2 + a3 * b3

theorem dot_example : dot 1 2 3 4 5 6 = 32 := by unfold dot; norm_num

/-- the cross product of the example and its orthogonality -/
theorem cross_example :
    (2 * 6 - 3 * 5 : ℝ) = -3 ∧ (3 * 4 - 1 * 6 : ℝ) = 6 ∧ (1 * 5 - 2 * 4 : ℝ) = -3 ∧
    dot (-3) 6 (-3) 1 2 3 = 0 ∧ dot (-3) 6 (-3) 4 5 6 = 0 := by
  unfold dot; norm_num

theorem lagrange_example : ((-3) ^ 2 + 6 ^ 2 + (-3) ^ 2 : ℝ) = 14 * 77 - 32 ^ 2 := by norm_num

/-- Lagrange's identity, general components. -/
theorem lagrange (a1 a2 a3 b1 b2 b3 : ℝ) :
    (a2 * b3 - a3 * b2) ^ 2 + (a3 * b1 - a1 * b3) ^ 2 + (a1 * b2 - a2 * b1) ^ 2
      = (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) - (a1 * b1 + a2 * b2 + a3 * b3) ^ 2 := by
  ring

/-- BAC–CAB: the x-component of `a × (b × c)` equals that of `b (a·c) − c (a·b)`;
the other components follow by cyclic relabelling, which we also check. -/
theorem bac_cab (a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ) :
    (a2 * (b1 * c2 - b2 * c1) - a3 * (b3 * c1 - b1 * c3)
        = b1 * (a1 * c1 + a2 * c2 + a3 * c3) - c1 * (a1 * b1 + a2 * b2 + a3 * b3)) ∧
    (a3 * (b2 * c3 - b3 * c2) - a1 * (b1 * c2 - b2 * c1)
        = b2 * (a1 * c1 + a2 * c2 + a3 * c3) - c2 * (a1 * b1 + a2 * b2 + a3 * b3)) ∧
    (a1 * (b3 * c1 - b1 * c3) - a2 * (b2 * c3 - b3 * c2)
        = b3 * (a1 * c1 + a2 * c2 + a3 * c3) - c3 * (a1 * b1 + a2 * b2 + a3 * b3)) := by
  refine ⟨by ring, by ring, by ring⟩

/-- the scalar triple product is invariant under cyclic permutation -/
theorem triple_cyclic (a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ) :
    a1 * (b2 * c3 - b3 * c2) + a2 * (b3 * c1 - b1 * c3) + a3 * (b1 * c2 - b2 * c1)
      = b1 * (c2 * a3 - c3 * a2) + b2 * (c3 * a1 - c1 * a3) + b3 * (c1 * a2 - c2 * a1) := by
  ring

/-! ## Gradient of `f = x² y + y z` at `(1, 2, 3)` -/

theorem dfdx : HasDerivAt (fun x : ℝ => x ^ 2 * 2 + 2 * 3) 4 1 := by
  have h := ((hasDerivAt_pow 2 (1 : ℝ)).mul_const 2).add_const (2 * 3)
  convert h using 1; norm_num

theorem dfdy : HasDerivAt (fun y : ℝ => (1 : ℝ) ^ 2 * y + y * 3) 4 2 := by
  have h := ((hasDerivAt_id' (2 : ℝ)).const_mul ((1 : ℝ) ^ 2)).add ((hasDerivAt_id' (2 : ℝ)).mul_const 3)
  convert h using 1; norm_num

theorem dfdz : HasDerivAt (fun z : ℝ => (1 : ℝ) ^ 2 * 2 + 2 * z) 2 3 := by
  have h := ((hasDerivAt_id' (3 : ℝ)).const_mul (2 : ℝ)).const_add ((1 : ℝ) ^ 2 * 2)
  convert h using 1; norm_num

theorem grad_norm : Real.sqrt (4 ^ 2 + 4 ^ 2 + 2 ^ 2) = 6 := by
  rw [show (4 ^ 2 + 4 ^ 2 + 2 ^ 2 : ℝ) = 6 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem directional : dot 4 4 2 (2 / 3) (1 / 3) (2 / 3) = 16 / 3 ∧
    (2 / 3 : ℝ) ^ 2 + (1 / 3) ^ 2 + (2 / 3) ^ 2 = 1 := by
  unfold dot; constructor <;> norm_num

/-! ## Second-derivative identities from the symmetry of mixed partials

`H i j` stands for `∂ᵢ∂ⱼ f`; `D i j k` stands for `∂ᵢ∂ⱼ F_k`. -/

theorem curl_grad_zero (H : Fin 3 → Fin 3 → ℝ) (hs : ∀ i j, H i j = H j i) :
    H 1 2 - H 2 1 = 0 ∧ H 2 0 - H 0 2 = 0 ∧ H 0 1 - H 1 0 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hs 1 2]; ring
  · rw [hs 2 0]; ring
  · rw [hs 0 1]; ring

theorem div_curl_zero (D : Fin 3 → Fin 3 → Fin 3 → ℝ) (hs : ∀ i j k, D i j k = D j i k) :
    (D 0 1 2 - D 0 2 1) + (D 1 2 0 - D 1 0 2) + (D 2 0 1 - D 2 1 0) = 0 := by
  rw [hs 1 0 2, hs 2 0 1, hs 2 1 0]; ring

/-- Rigid rotation `v = ω × r = (ω₂ z − ω₃ y, ω₃ x − ω₁ z, ω₁ y − ω₂ x)`.
The partial derivatives of this linear field are its coefficients, e.g.
`∂v_z/∂y = ω₁`, `∂v_y/∂z = −ω₁`, so `curl v = 2ω`, and `div v = 0`. -/
theorem curl_rigid (w1 w2 w3 : ℝ) :
    (w1 - (-w1) = 2 * w1) ∧ (w2 - (-w2) = 2 * w2) ∧ (w3 - (-w3) = 2 * w3) ∧
    ((0 : ℝ) + 0 + 0 = 0) := by
  refine ⟨by ring, by ring, by ring, by ring⟩

/-! ## Integral theorems on examples -/

theorem int_x : ∫ x in (0 : ℝ)..1, x = 1 / 2 := by
  simp [integral_id]

/-- Unit cube, `F = (xy, yz, zx)`: `∭ (x+y+z) = 3 · 1/2`, and the flux is `1/2` through each of
the faces `x = 1, y = 1, z = 1` and `0` through the other three. -/
theorem cube_divergence : (1 / 2 + 1 / 2 + 1 / 2 : ℝ) = 3 / 2 ∧
    ((1 / 2 - 0) + (1 / 2 - 0) + (1 / 2 - 0) : ℝ) = 3 / 2 := by
  constructor <;> norm_num

/-- Sphere of radius `R`, `F = r`: volume side `3 · (4/3)πR³`, surface side `R · 4πR²`. -/
theorem sphere_divergence (R : ℝ) : 3 * (4 / 3 * π * R ^ 3) = R * (4 * π * R ^ 2) := by ring

theorem sphere_R2 : 3 * (4 / 3 * π * 2 ^ 3) = 32 * π := by ring

/-- Circle of radius `R`, `F = (−y, x)`: on `r(t) = (R cos t, R sin t)` the integrand
`F · r'(t) = R² sin² t + R² cos² t = R²`. -/
theorem integrand (R t : ℝ) :
    (-(R * sin t)) * (-(R * sin t)) + (R * cos t) * (R * cos t) = R ^ 2 := by
  have h := sin_sq_add_cos_sq t
  calc (-(R * sin t)) * (-(R * sin t)) + (R * cos t) * (R * cos t)
      = R ^ 2 * (sin t ^ 2 + cos t ^ 2) := by ring
    _ = R ^ 2 := by rw [h]; ring

theorem circulation (R : ℝ) : ∫ t in (0 : ℝ)..(2 * π), R ^ 2 = 2 * π * R ^ 2 := by
  rw [intervalIntegral.integral_const, smul_eq_mul]; ring

theorem stokes_disk (R : ℝ) : 2 * π * R ^ 2 = 2 * (π * R ^ 2) := by ring

end WikiPhysics.VectorCalculus
