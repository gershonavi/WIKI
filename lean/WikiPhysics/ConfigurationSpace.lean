import WikiPhysics.Basic

/-!
# Configuration space (מרחב קונפיגורציה)

Checks of the derivations and worked numbers in the article.

Exact statements:
* `collision_conserves`: the elastic collision map conserves momentum and energy and reverses the relative velocity;
* `scaled_reflection`: in mass-scaled velocities the same map preserves length (a reflection in the configuration plane);
* `three`, `thirty_one`, `three_hundred_fourteen`: the block-and-wall system with mass ratios 1, 100, 10000 has exactly
  3, 31 and 314 collisions (exact integer simulation);
* `double_pendulum_det`: the determinant of the mass matrix is `m₂ l₁² l₂² (m₁ + m₂ sin² δ)`, positive for every shape;
* `arm_up`, `arm_down`: two joint settings of a two-link arm reach the same point `(1,1)`.

Experiment (one axiom):
* `gammaN2` with `gammaN2_bar`: heat-capacity ratio of nitrogen near room temperature, 1.400 (from memory); the bar
  `±0.005` is **ours**.
* `rigid_rotor_within_error_bar`: a five-dimensional configuration space (centre of mass and direction) gives 7/5, inside;
  `six_with_spring_outside_error_bar`: with the vibration also active the value would be 9/7, excluded.

Not checked here: Galperin's theorem for all mass ratios, the topology of `SO(3)`, exchange statistics.
-/

namespace WikiPhysics.ConfigurationSpace

noncomputable section

/-! ## Two blocks and a wall -/

theorem collision_conserves (M m V v : ℝ) (h : M + m ≠ 0) :
    M * (((M - m) * V + 2 * m * v) / (M + m)) + m * ((2 * M * V - (M - m) * v) / (M + m)) = M * V + m * v ∧
    M * (((M - m) * V + 2 * m * v) / (M + m)) ^ 2 + m * ((2 * M * V - (M - m) * v) / (M + m)) ^ 2
      = M * V ^ 2 + m * v ^ 2 ∧
    ((M - m) * V + 2 * m * v) / (M + m) - (2 * M * V - (M - m) * v) / (M + m) = -(V - v) := by
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- with `a² = M`, `b² = m`, kinetic energy is the squared length of `(aV, bv)`. -/
theorem scaled_reflection (a b V v : ℝ) (h : a ^ 2 + b ^ 2 ≠ 0) :
    (a * (((a ^ 2 - b ^ 2) * V + 2 * b ^ 2 * v) / (a ^ 2 + b ^ 2))) ^ 2 +
      (b * ((2 * a ^ 2 * V - (a ^ 2 - b ^ 2) * v) / (a ^ 2 + b ^ 2))) ^ 2 = (a * V) ^ 2 + (b * v) ^ 2 := by
  field_simp
  ring

/-- number of collisions, starting from velocities `V` (large block) and `v` (small block next to the wall).  The common
positive factor `M + 1` of the collision map is dropped, so everything stays an integer. -/
def bounces (M : ℤ) : ℕ → ℤ → ℤ → ℕ
  | 0, _, _ => 0
  | n + 1, V, v =>
    if V < v then 1 + bounces M n ((M - 1) * V + 2 * v) (2 * M * V - (M - 1) * v)
    else if v < 0 then 1 + bounces M n V (-v)
    else 0

theorem three : bounces 1 10 (-1) 0 = 3 := by decide
theorem thirty_one : bounces 100 40 (-1) 0 = 31 := by decide +kernel
theorem three_hundred_fourteen : bounces 10000 400 (-1) 0 = 314 := by decide +kernel

/-! ## Double pendulum -/

theorem double_pendulum_det (m₁ m₂ l₁ l₂ δ : ℝ) :
    (m₁ + m₂) * l₁ ^ 2 * (m₂ * l₂ ^ 2) - (m₂ * l₁ * l₂ * Real.cos δ) ^ 2
      = m₂ * l₁ ^ 2 * l₂ ^ 2 * (m₁ + m₂ * Real.sin δ ^ 2) := by
  have h := Real.sin_sq_add_cos_sq δ
  linear_combination (-(m₂ ^ 2 * l₁ ^ 2 * l₂ ^ 2)) * h

theorem double_pendulum_pos (m₁ m₂ l₁ l₂ δ : ℝ) (h1 : 0 < m₁) (h2 : 0 < m₂) (h3 : 0 < l₁) (h4 : 0 < l₂) :
    0 < m₂ * l₁ ^ 2 * l₂ ^ 2 * (m₁ + m₂ * Real.sin δ ^ 2) := by positivity

/-! ## Robot arm -/

theorem arm_down : Real.cos 0 + Real.cos (0 + Real.pi / 2) = 1 ∧ Real.sin 0 + Real.sin (0 + Real.pi / 2) = 1 := by
  simp

theorem arm_up : Real.cos (Real.pi / 2) + Real.cos (Real.pi / 2 + -(Real.pi / 2)) = 1 ∧
    Real.sin (Real.pi / 2) + Real.sin (Real.pi / 2 + -(Real.pi / 2)) = 1 := by
  simp

/-! ## Counting dimensions -/

axiom gammaN2 : ℝ
axiom gammaN2_bar : (pm 1.400 0.005).mem gammaN2

/-- `γ = (f + 2)/f` with `f` active quadratic terms. -/
def gam (f : ℝ) : ℝ := (f + 2) / f

theorem rigid_rotor_within_error_bar : (pm 1.400 0.005).mem (gam 5) := by
  constructor
  · show (1.400 - 0.005 : ℝ) ≤ _; unfold gam; norm_num
  · show _ ≤ (1.400 + 0.005 : ℝ); unfold gam; norm_num

theorem six_with_spring_outside_error_bar : gam 7 < gammaN2 := by
  have h : (1.400 - 0.005 : ℝ) ≤ gammaN2 := gammaN2_bar.1
  have : gam 7 < 1.29 := by unfold gam; norm_num
  linarith

end

end WikiPhysics.ConfigurationSpace
