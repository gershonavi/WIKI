import WikiPhysics.Basic

/-!
# Bagger–Lambert–Gustavsson action — exact algebra (no experiment)

There is no measurement to compare with: M2-branes have not been observed, and this file
contains **no experimental axiom**. It checks, exactly, the algebraic facts used in the article.

* `br` is the 3-bracket of the Lie 3-algebra A₄, [x,y,z]^d = ε^{abcd} x_a y_b z_c, written out as
  signed 3 × 3 minors.
* `br_antisymm₁₂`, `br_antisymm₂₃`: the bracket is totally antisymmetric.
* `fundamental_identity`: [x,y,[z,u,v]] = [[x,y,z],u,v] + [z,[x,y,u],v] + [z,u,[x,y,v]] for all
  x y z u v ∈ ℝ⁴ (proved by `ring`, not by examples).
* `trace_invariant`: ⟨[x,y,z],w⟩ = −⟨z,[x,y,w]⟩ (the inner product is invariant).
* `potential_example`: for X¹ = a e₁, X² = b e₂, X³ = c e₃ the bracket squared is (abc)², so the
  potential (1/12)·6·(abc)² = (abc)²/2 (in units with 2π/k = 1).
* `dof_*`: 11 − 3 = 8 scalars; 32 real spinor components halved by the brane projection and by
  the Dirac equation give 8 fermionic on-shell degrees of freedom.
* `scaling_*`: with [X] = 1/2 in three dimensions the sextic term has dimension 3, so the
  potential is classically scale invariant.
* `abjm_coefficient`: (32)³ / 384² = 2/9, i.e. 32^{3/2}/384 = √2/3, the coefficient of the
  M2-brane free energy F = (√2 π/3) k^{1/2} N^{3/2} from AdS₄ × S⁷/ℤ_k.
-/

namespace WikiPhysics.BLGAction

def det3 (a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ) : ℝ :=
  a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)

/-- The A₄ 3-bracket. -/
def br (x y z : Fin 4 → ℝ) : Fin 4 → ℝ := fun d =>
  match d with
  | 0 => -det3 (x 1) (x 2) (x 3) (y 1) (y 2) (y 3) (z 1) (z 2) (z 3)
  | 1 => det3 (x 0) (x 2) (x 3) (y 0) (y 2) (y 3) (z 0) (z 2) (z 3)
  | 2 => -det3 (x 0) (x 1) (x 3) (y 0) (y 1) (y 3) (z 0) (z 1) (z 3)
  | 3 => det3 (x 0) (x 1) (x 2) (y 0) (y 1) (y 2) (z 0) (z 1) (z 2)

def dot (x y : Fin 4 → ℝ) : ℝ := x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3

theorem br_antisymm₁₂ (x y z : Fin 4 → ℝ) : br y x z = -br x y z := by
  funext d; fin_cases d <;> simp [br, det3] <;> ring

theorem br_antisymm₂₃ (x y z : Fin 4 → ℝ) : br x z y = -br x y z := by
  funext d; fin_cases d <;> simp [br, det3] <;> ring

theorem fundamental_identity (x y z u v : Fin 4 → ℝ) :
    br x y (br z u v) = fun d => br (br x y z) u v d + br z (br x y u) v d + br z u (br x y v) d := by
  funext d; fin_cases d <;> simp [br, det3] <;> ring

theorem trace_invariant (x y z w : Fin 4 → ℝ) : dot (br x y z) w = -dot z (br x y w) := by
  simp [dot, br, det3]; ring

def e (i : Fin 4) : Fin 4 → ℝ := fun j => if j = i then 1 else 0

theorem potential_example (a b c : ℝ) :
    dot (br (a • e 0) (b • e 1) (c • e 2)) (br (a • e 0) (b • e 1) (c • e 2)) = (a * b * c) ^ 2 := by
  simp [dot, br, det3, e]; ring

theorem dof_scalars : (11 : ℕ) - 3 = 8 := by norm_num
theorem dof_fermions : (32 : ℕ) / 2 / 2 = 8 := by norm_num

theorem scaling_kinetic : (1 / 2 : ℚ) + 1 / 2 + 1 + 1 = 3 := by norm_num
theorem scaling_potential : 6 * (1 / 2 : ℚ) = 3 := by norm_num
theorem scaling_fermion : 1 + 1 + 1 = (3 : ℚ) := by norm_num

theorem abjm_coefficient : ((32 : ℚ) ^ 3) / 384 ^ 2 = 2 / 9 := by norm_num

end WikiPhysics.BLGAction
