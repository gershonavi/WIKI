import Mathlib

/-!
# Euler characteristic — מאפיין אוילר

No experimental axiom: counting and algebra. The invariance itself (that V − E + F does not depend on the subdivision) is NOT proved here.

* `two_trees`: E = (V−1) + (F−1) gives V − E + F = 2. `torus_grid`: an m×n grid on a torus has mn − 2mn + mn = 0.
* `genus`: adding g times (0 − 2) to 2. `platonic_condition`: pF = 2E, qV = 2E, V − E + F = 2 with E > 0 force (p−2)(q−2) < 4;
  `platonic_list`: the only solutions with p, q ≥ 3 are the five pairs. `platonic_table`.
* `pentagons`: a closed net of pentagons and hexagons, three at a vertex, with χ = 2 has exactly twelve pentagons.
* `planar_bound`, `k5`, `k33`. `descartes`: the total angle defect is 360·χ. `polytopes_4d`, `wind`.
-/

namespace WikiPhysics.EulerCharacteristicBasics

theorem two_trees (V E F : ℤ) (h : E = (V - 1) + (F - 1)) : V - E + F = 2 := by linarith

theorem torus_grid (m n : ℤ) : m * n - 2 * (m * n) + m * n = 0 := by ring

theorem genus (chi : ℕ → ℤ) (h0 : chi 0 = 2) (h : ∀ g, chi (g + 1) = chi g + 0 - 2) (g : ℕ) : chi g = 2 - 2 * g := by
  induction g with
  | zero => simp [h0]
  | succ k ih => rw [h, ih]; push_cast; ring

theorem platonic_condition (p q V E F : ℝ) (hp : 0 < p) (hq : 0 < q) (hE : 0 < E) (h1 : p * F = 2 * E) (h2 : q * V = 2 * E) (h3 : V - E + F = 2) :
    (p - 2) * (q - 2) < 4 := by
  have k : p * q * 2 = E * (2 * p + 2 * q - p * q) := by
    have a : p * q * (V - E + F) = p * q * 2 := by rw [h3]
    have b : p * q * (V - E + F) = p * (q * V) - p * q * E + q * (p * F) := by ring
    rw [b, h1, h2] at a
    linarith
  have pos : 0 < E * (2 * p + 2 * q - p * q) := by rw [← k]; positivity
  have h := (mul_pos_iff_of_pos_left hE).mp pos
  nlinarith

theorem platonic_list (p q : ℕ) (hp : 3 ≤ p) (hq : 3 ≤ q) (h : (p - 2) * (q - 2) < 4) :
    (p = 3 ∧ q = 3) ∨ (p = 4 ∧ q = 3) ∨ (p = 3 ∧ q = 4) ∨ (p = 5 ∧ q = 3) ∨ (p = 3 ∧ q = 5) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hq
  have e1 : 3 + a - 2 = a + 1 := by omega
  have e2 : 3 + b - 2 = b + 1 := by omega
  rw [e1, e2] at h
  have ha : a < 3 := by nlinarith
  have hb : b < 3 := by nlinarith
  interval_cases a <;> interval_cases b <;> first | omega | simp_all

theorem platonic_table : (4 : ℤ) - 6 + 4 = 2 ∧ (8 : ℤ) - 12 + 6 = 2 ∧ (6 : ℤ) - 12 + 8 = 2 ∧ (20 : ℤ) - 30 + 12 = 2 ∧ (12 : ℤ) - 30 + 20 = 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem pentagons (P H V E F : ℝ) (h1 : F = P + H) (h2 : 2 * E = 5 * P + 6 * H) (h3 : 3 * V = 5 * P + 6 * H) (h : V - E + F = 2) : P = 12 := by linarith

theorem planar_bound (V E F : ℝ) (h : V - E + F = 2) (h3 : 3 * F ≤ 2 * E) : E ≤ 3 * V - 6 := by linarith

theorem planar_bound_no_triangles (V E F : ℝ) (h : V - E + F = 2) (h4 : 4 * F ≤ 2 * E) : E ≤ 2 * V - 4 := by linarith

theorem k5 : ¬ (10 : ℝ) ≤ 3 * 5 - 6 := by norm_num
theorem k33 : ¬ (9 : ℝ) ≤ 2 * 6 - 4 := by norm_num

/-- A is the sum of all face angles: Σ 180(k − 2) with Σ k = 2E over F faces -/
theorem descartes (V E F A : ℝ) (hA : A = 180 * (2 * E) - 360 * F) : 360 * V - A = 360 * (V - E + F) := by rw [hA]; ring

theorem defects : 4 * 180 = 720 ∧ 8 * 90 = 720 ∧ 6 * 120 = 720 ∧ 20 * 36 = 720 ∧ 12 * 60 = 720 := by decide

theorem polytopes_4d : (5 : ℤ) - 10 + 10 - 5 = 0 ∧ (16 : ℤ) - 32 + 24 - 8 = 0 ∧ (24 : ℤ) - 96 + 96 - 24 = 0 ∧ (120 : ℤ) - 720 + 1200 - 600 = 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem pixel_ring : (16 : ℤ) - 24 + 8 = 0 ∧ (16 : ℤ) - 24 + 9 = 1 := by constructor <;> norm_num

theorem wind : (5 : ℤ) + 4 - 7 = 2 := by norm_num

end WikiPhysics.EulerCharacteristicBasics
