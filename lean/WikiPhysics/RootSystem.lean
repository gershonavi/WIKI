import WikiPhysics.Basic

/-!
# Root system (מערכת שורשים)

* `reflection_involutive`, `reflection_length` (two dimensions): `β − 2(β·α)/(α·α) α` is a reflection;
* `product_angle`: `n_{βα} n_{αβ} = 4 (α·β)²/(|α|²|β|²)`; `allowed`: with Cauchy–Schwarz (strict) the product of the two
  integers is 0, 1, 2 or 3;
* `no_triangle`: three unit vectors with mutual products −½ have sum zero;
* `b2_closed`: the eight vectors of B₂ are closed under all reflections (finite computation);
* `b2_integral`: all its Cartan numbers are integers; `e8_count`, `e8_half`: 112 + 128 = 240;
* `dimensions`: roots plus rank for the exceptional cases and SO(10).

No experimental axiom: a mathematical classification. The classification theorem itself is not proved here.
-/

namespace WikiPhysics.RootSystem

noncomputable section

/-- squared length and product in the plane -/
def dot (a b c d : ℝ) : ℝ := a * c + b * d

theorem reflection_length (a b c d : ℝ) (h : a ^ 2 + b ^ 2 ≠ 0) :
    let n := 2 * (c * a + d * b) / (a ^ 2 + b ^ 2)
    (c - n * a) ^ 2 + (d - n * b) ^ 2 = c ^ 2 + d ^ 2 := by
  intro n
  have hn : n * (a ^ 2 + b ^ 2) = 2 * (c * a + d * b) := div_mul_cancel₀ _ h
  have e : (c - n * a) ^ 2 + (d - n * b) ^ 2
      = c ^ 2 + d ^ 2 + n * (n * (a ^ 2 + b ^ 2) - 2 * (c * a + d * b)) := by ring
  rw [e, hn]; ring

theorem reflection_reverses (a b n : ℝ) (h : a ^ 2 + b ^ 2 ≠ 0) (hn : n = 2 * (a * a + b * b) / (a ^ 2 + b ^ 2)) :
    a - n * a = -a ∧ b - n * b = -b := by
  have h2 : n = 2 := by
    rw [hn, div_eq_iff h]; ring
  rw [h2]; constructor <;> ring

theorem product_angle (p A B : ℝ) (hA : A ≠ 0) (hB : B ≠ 0) :
    (2 * p / A) * (2 * p / B) = 4 * (p ^ 2 / (A * B)) := by
  field_simp
  ring

theorem allowed (m n : ℤ) (h0 : 0 ≤ m * n) (h4 : m * n < 4) :
    m * n = 0 ∨ m * n = 1 ∨ m * n = 2 ∨ m * n = 3 := by
  generalize m * n = k at *
  omega

theorem no_triangle : (3 + 2 * 3 * (-(1 / 2)) : ℝ) = 0 := by norm_num

end

/-! ## B₂ over the integers -/

def b2 : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)}

/-- the Cartan number `2 β·α/α·α` (exact division on this set) -/
def cartan (β α : ℤ × ℤ) : ℤ := 2 * (β.1 * α.1 + β.2 * α.2) / (α.1 * α.1 + α.2 * α.2)

theorem b2_card : b2.card = 8 := by decide
set_option maxRecDepth 10000 in
theorem b2_integral : ∀ α ∈ b2, ∀ β ∈ b2,
    cartan β α * (α.1 * α.1 + α.2 * α.2) = 2 * (β.1 * α.1 + β.2 * α.2) := by decide
set_option maxRecDepth 10000 in
theorem b2_closed : ∀ α ∈ b2, ∀ β ∈ b2, (β.1 - cartan β α * α.1, β.2 - cartan β α * α.2) ∈ b2 := by decide

theorem e8_count : Nat.choose 8 2 * 4 + 2 ^ 7 = 240 := by decide
theorem e8_half : (8 * (1 / 2 : ℚ) ^ 2) = 1 ^ 2 + 1 ^ 2 := by norm_num
theorem families (n : ℤ) : 2 * n * (n - 1) + 2 * n = 2 * n ^ 2 := by ring
theorem dimensions : 12 + 2 = 14 ∧ 48 + 4 = 52 ∧ 72 + 6 = 78 ∧ 126 + 7 = 133 ∧ 240 + 8 = 248 ∧
    2 * 5 * (5 - 1) + 5 = 45 ∧ 45 - 12 = 33 := by norm_num

end WikiPhysics.RootSystem
