import Mathlib

/-!
# SO(4), rotations in four dimensions — SO(4)

* `simple_example`, `double_example`: displacement angles for η = 45°.
* `isoclinic_displacement`: with β = α every half-line moves by α.
* `trace_formula`: (2 cos α + 2 cos β)/4 = cos((α+β)/2) cos((α−β)/2).
* `quaternion_norm`: left multiplication multiplies the squared length by the squared norm.
* `left_right_example`: Q_L Q_R = i for the 90°/30° rotation.
* `comm_*`: so(4) relations [J,J] = J, [J,K] = K, [K,K] = J for explicit generators.
* `hydrogen_square`, `hydrogen_degeneracy`: 4j(j+1)+1 = (2j+1)², and 1+3+5 = 9.
* `icosian_count`: 120·120/2 = 7200.
* `balmer_ratio_within_error_bar`: the predicted ratio 27/20 of the first two Balmer wavelengths.

Experimental axioms: Balmer wavelengths in air, 656.28 and 486.13 nm, quoted from memory. The bar
±0.02 nm is ours; it covers rounding and the fine structure of the lines, not a published error.
Not proved here: the classification of rotations and the covering map as group statements.
-/

namespace WikiPhysics.RotationsFourDimensions

noncomputable section

open Real

/-- cosine of the displacement of a half-line with cos²η = c, sin²η = 1 − c -/
def cosZeta (c ca cb : ℝ) : ℝ := c * ca + (1 - c) * cb

theorem simple_example : cosZeta (1 / 2) 0 1 = 1 / 2 := by unfold cosZeta; norm_num

theorem double_example : cosZeta (1 / 2) 0 (√3 / 2) = √3 / 4 := by unfold cosZeta; ring

theorem isoclinic_displacement (c ca : ℝ) : cosZeta c ca ca = ca := by unfold cosZeta; ring

theorem trace_formula (a b : ℝ) :
    (2 * Real.cos a + 2 * Real.cos b) / 4 = Real.cos ((a + b) / 2) * Real.cos ((a - b) / 2) := by
  have h := Real.cos_add_cos a b
  linarith

/-- left multiplication by q0 + q1 i + q2 j + q3 k preserves length up to |q|² -/
theorem quaternion_norm (q0 q1 q2 q3 u x y z : ℝ) :
    (q0 * u - q1 * x - q2 * y - q3 * z) ^ 2 + (q0 * x + q1 * u + q2 * z - q3 * y) ^ 2
      + (q0 * y - q1 * z + q2 * u + q3 * x) ^ 2 + (q0 * z + q1 * y - q2 * x + q3 * u) ^ 2
      = (q0 ^ 2 + q1 ^ 2 + q2 ^ 2 + q3 ^ 2) * (u ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) := by ring

theorem left_right_example :
    1 / 2 * (√3 / 2) - √3 / 2 * (1 / 2) = 0 ∧ 1 / 2 * (1 / 2) + √3 / 2 * (√3 / 2) = 1 := by
  have h : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  constructor
  · ring
  · linarith

/-- points are (u, x, y, z); generators of rotations in the coordinate planes -/
abbrev P := ℝ × ℝ × ℝ × ℝ

def J1 (p : P) : P := (0, 0, -p.2.2.2, p.2.2.1)
def J2 (p : P) : P := (0, p.2.2.2, 0, -p.2.1)
def J3 (p : P) : P := (0, -p.2.2.1, p.2.1, 0)
def K1 (p : P) : P := (-p.2.1, p.1, 0, 0)
def K2 (p : P) : P := (-p.2.2.1, 0, p.1, 0)
def K3 (p : P) : P := (-p.2.2.2, 0, 0, p.1)

def comm (A B : P → P) (p : P) : P :=
  ((A (B p)).1 - (B (A p)).1, (A (B p)).2.1 - (B (A p)).2.1,
    (A (B p)).2.2.1 - (B (A p)).2.2.1, (A (B p)).2.2.2 - (B (A p)).2.2.2)

theorem comm_J1_J2 (p : P) : comm J1 J2 p = J3 p := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    (try simp only [comm, J1, J2, J3]) <;> (try ring)

theorem comm_J1_K2 (p : P) : comm J1 K2 p = K3 p := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    (try simp only [comm, J1, K2, K3]) <;> (try ring)

theorem comm_K1_K2 (p : P) : comm K1 K2 p = J3 p := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    (try simp only [comm, K1, K2, J3]) <;> (try ring)

theorem comm_J1_K1 (p : P) : comm J1 K1 p = (0, 0, 0, 0) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    (try simp only [comm, J1, K1]) <;> (try ring)

theorem hydrogen_square (j : ℝ) : 4 * (j * (j + 1)) + 1 = (2 * j + 1) ^ 2 := by ring

/-- Σ_{l<n} (2l+1) = n² -/
theorem hydrogen_degeneracy (n : ℕ) : ∑ l ∈ Finset.range n, (2 * l + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

theorem icosian_count : 120 * 120 / 2 = 7200 := by norm_num

theorem parameters : 4 * 3 / 2 = 6 := by norm_num

/-- ratio of the first two Balmer wavelengths from E = −Ry/n² -/
def balmer : ℝ := (1 / 4 - 1 / 16) / (1 / 4 - 1 / 9)

theorem balmer_eq : balmer = 27 / 20 := by unfold balmer; norm_num

axiom lamA : ℝ
/-- Hα in air, nm; our bar -/
axiom lamA_bar : |lamA - 656.28| ≤ 0.02
axiom lamB : ℝ
/-- Hβ in air, nm; our bar -/
axiom lamB_bar : |lamB - 486.13| ≤ 0.02

theorem balmer_ratio_within_error_bar : |lamA - balmer * lamB| < 0.06 := by
  have a := abs_le.mp lamA_bar
  have b := abs_le.mp lamB_bar
  rw [balmer_eq, abs_lt]
  constructor <;> linarith [a.1, a.2, b.1, b.2]

end

end WikiPhysics.RotationsFourDimensions
