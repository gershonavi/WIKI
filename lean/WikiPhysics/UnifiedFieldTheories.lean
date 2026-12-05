import WikiPhysics.Basic

/-!
# תורות שדה מאוחדות קלאסיות — two numbers behind the program

* Electric vs gravitational attraction between a proton and an electron:
  `e²/(4πε₀ G m_p m_e) ≈ 2.27 × 10³⁹` — independent of distance.
* Kaluza–Klein: charge quantization ties the radius of the fifth dimension to the fine-structure
  constant, `α = 16π ℓ_P²/R²`, i.e. `R = ℓ_P √(16π/α) ≈ 83 ℓ_P ≈ 1.3 × 10⁻³³ m`, and the
  circumference `2πR ≈ 8.4 × 10⁻³³ m` (Klein 1926: ≈ 0.8 × 10⁻³⁰ cm).
-/

namespace WikiPhysics.UnifiedFieldTheories
open WikiPhysics

/-- Newton's constant, measured (CODATA 2018): `6.67430(15) × 10⁻¹¹`. -/
axiom G : ℝ
axiom G_bar : (pm 6.67430e-11 0.00015e-11).mem G

/-- `e²/(4πε₀)` in J·m (from `α ħ c`; CODATA): 2.307077 × 10⁻²⁸. -/
def ke2 : ℝ := 2.307077e-28
def m_p : ℝ := 1.67262192e-27

/-- Ratio of electric to gravitational attraction, proton–electron: between 2.26 and 2.28 × 10³⁹. -/
theorem force_ratio : 2.26e39 < ke2 / (G * m_p * m_e) ∧ ke2 / (G * m_p * m_e) < 2.28e39 := by
  obtain ⟨g1, g2⟩ := G_bar
  obtain ⟨e1, e2⟩ := m_e_bar
  simp only [pm] at g1 g2
  unfold ke2 m_p
  have hG : 0 < G := by linarith
  have he : 0 < m_e := by linarith
  have hpos : 0 < G * 1.67262192e-27 * m_e := by positivity
  have prod_lo : 6.67415e-11 * 1.67262192e-27 * 9.1093837111e-31 ≤ G * 1.67262192e-27 * m_e := by
    have := mul_le_mul g1 e1 (by norm_num) hG.le
    nlinarith
  have prod_hi : G * 1.67262192e-27 * m_e ≤ 6.67445e-11 * 1.67262192e-27 * 9.1093837167e-31 := by
    have := mul_le_mul g2 e2 he.le (by norm_num)
    nlinarith
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

/-- Klein's radius in Planck lengths: `√(16π · 137.036)` is between 82.9 and 83.1. -/
theorem klein_factor : (82.9 : ℝ) ^ 2 < 16 * Real.pi * 137.036 ∧ 16 * Real.pi * 137.036 < (83.1 : ℝ) ^ 2 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor <;> nlinarith

/-- With `ℓ_P = 1.616 × 10⁻³⁵ m`: `R ≈ 1.34 × 10⁻³³ m`, circumference `2πR` between 8.4 and 8.5 × 10⁻³³ m. -/
theorem klein_circumference :
    (8.4e-33 : ℝ) < 2 * Real.pi * (83 * 1.616e-35) ∧ 2 * Real.pi * (83 * 1.616e-35) < 8.5e-33 := by
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  constructor <;> nlinarith

/-- Kaluza's metric ansatz, schematically: the 5D line element `g_{μν}dx^μ dx^ν + (dy + A_μ dx^μ)²`
expands to the 4D metric, a cross term `2 A_μ dx^μ dy`, and `A_μ A_ν dx^μ dx^ν` — one dimension shown. -/
theorem kaluza_expand (g A dx dy : ℝ) :
    g * dx ^ 2 + (dy + A * dx) ^ 2 = (g + A ^ 2) * dx ^ 2 + 2 * A * dx * dy + dy ^ 2 := by ring

end WikiPhysics.UnifiedFieldTheories
