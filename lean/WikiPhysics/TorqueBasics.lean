import WikiPhysics.Basic

/-!
# Torque — מומנט כוח

* `cross_self`, `cross_add`: components of r × F; v × v = 0 and Varignon's theorem. `couple`: r₁ × F − r₂ × F = (r₁ − r₂) × F.
* `internal`: (r₁ − r₂) × λ(r₁ − r₂) = 0.
* `example_vector`, `spanner`, `bucket`, `falling_rod`, `ladder`, `lever`, `plank`, `power`, `precession`.
* `moon_torque`, `day_lengthening`: from the recession of the Moon to the lengthening of the day (Moon only).

**Experimental axioms, published bars:** recession 38.30 ± 0.09 mm per year (lunar laser ranging); lengthening of the day from ancient
eclipses 1.78 ± 0.03 ms per century. `day_outside_error_bar`: the contribution of the Moon alone, 2.08–2.11, is *outside* the second bar;
the difference (solar tide, post-glacial rebound) is explained in the article and is not modelled here.

**From memory:** L = 2.856e34 J s for the orbit, r = 3.844e8 m, C = 8.034e37 kg m².
-/

namespace WikiPhysics.TorqueBasics

noncomputable section

/-- mm per year -/
axiom recession : ℝ
axiom recession_bar : (pm 38.30 0.09).mem recession
/-- ms per century -/
axiom dayObserved : ℝ
axiom dayObserved_bar : (pm 1.78 0.03).mem dayObserved

/-- z component of the cross product; the other two follow by cyclic renaming -/
def crossZ (x y Fx Fy : ℝ) : ℝ := x * Fy - y * Fx

theorem cross_self (x y m : ℝ) : crossZ x y (m * x) (m * y) = 0 := by unfold crossZ; ring

theorem cross_add (x y Fx Fy Gx Gy : ℝ) : crossZ x y (Fx + Gx) (Fy + Gy) = crossZ x y Fx Fy + crossZ x y Gx Gy := by unfold crossZ; ring

theorem couple (x1 y1 x2 y2 Fx Fy : ℝ) : crossZ x1 y1 Fx Fy + crossZ x2 y2 (-Fx) (-Fy) = crossZ (x1 - x2) (y1 - y2) Fx Fy := by
  unfold crossZ; ring

theorem internal (x1 y1 x2 y2 l : ℝ) :
    crossZ x1 y1 (l * (x1 - x2)) (l * (y1 - y2)) + crossZ x2 y2 (-(l * (x1 - x2))) (-(l * (y1 - y2))) = 0 := by unfold crossZ; ring

theorem example_vector : crossZ 2 1 (-1) 3 = 7 := by unfold crossZ; norm_num

theorem spanner : (0.3 : ℝ) * 200 = 60 ∧ (0.3 : ℝ) * 200 * (1 / 2) = 30 := by norm_num

theorem bucket (m M g a T : ℝ) (h1 : m * g - T = m * a) (h2 : T = M / 2 * a) (hp : 0 < m + M / 2) : a = m / (m + M / 2) * g := by
  have h3 : (m + M / 2) * a = m * g := by linarith
  rw [div_mul_eq_mul_div, eq_div_iff hp.ne']
  linarith

theorem bucket_numbers : (5 : ℝ) / (5 + 10 / 2) * 9.8 = 4.9 ∧ (10 : ℝ) / 2 * 4.9 = 24.5 := by norm_num

theorem falling_rod (m g l al : ℝ) (hm : m ≠ 0) (hl : l ≠ 0) (h : m * g * (l / 2) = 1 / 3 * m * l ^ 2 * al) : al * l = 3 / 2 * g := by
  have h1 : (m * l) * (al * l - 3 / 2 * g) = 0 := by linear_combination -3 * h
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact absurd h2 (mul_ne_zero hm hl)
  · linarith

/-- wall force H, half length d·cos, d·sin: H (l s) = W (l/2) k -/
theorem ladder (H W l s k : ℝ) (hl : l ≠ 0) (hs : s ≠ 0) (h : H * (l * s) = W * (l / 2 * k)) : H = W * k / (2 * s) := by
  have h1 : l * (H * (2 * s) - W * k) = 0 := by linear_combination 2 * h
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact absurd h2 hl
  · rw [eq_div_iff (mul_ne_zero two_ne_zero hs)]; linarith

theorem lever : (1800 : ℝ) * 0.2 / 1.8 = 200 := by norm_num

theorem plank (x R1 R2 : ℝ) (h1 : 4 * R2 = 700 * x + 300 * 3) (h2 : R1 + R2 = 1000) : R1 = 775 - 175 * x ∧ (R1 = 0 ↔ x = 31 / 7) := by
  constructor
  · linarith
  · constructor <;> intro h <;> linarith

theorem power : (94 : ℝ) < 300 * (3000 * (2 * 3.1415) / 60) / 1000 ∧ (300 : ℝ) * (3000 * (2 * 3.1416) / 60) / 1000 < 94.3 := by constructor <;> norm_num

theorem precession : (0.32 : ℝ) < 2 * 9.8 * 0.15 / (2 * 0.3 ^ 2 * (2 * 3.1416 * 8)) ∧ (2 : ℝ) * 9.8 * 0.15 / (2 * 0.3 ^ 2 * (2 * 3.1415 * 8)) < 0.33 := by
  constructor <;> norm_num

/-- L/2 · ṙ/r with ṙ in mm per year of 3.15576e7 s -/
def moonTorque (v : ℝ) : ℝ := 2.856e34 / 2 * (v / 1000 / 3.15576e7) / 3.844e8

theorem moon_torque : (4.49e16 : ℝ) < moonTorque recession ∧ moonTorque recession < 4.53e16 := by
  obtain ⟨a, b⟩ := recession_bar
  dsimp only [pm] at a b
  have e : moonTorque recession = recession * (2.856e34 / 2 / 1000 / 3.15576e7 / 3.844e8) := by unfold moonTorque; ring
  have c1 : (1.177e15 : ℝ) < 2.856e34 / 2 / 1000 / 3.15576e7 / 3.844e8 := by norm_num
  have c2 : (2.856e34 : ℝ) / 2 / 1000 / 3.15576e7 / 3.844e8 < 1.178e15 := by norm_num
  rw [e]
  constructor <;> nlinarith

/-- P²/(2π) · τ/C per century of 3.15576e9 s, in ms -/
def dayRate (t : ℝ) : ℝ := 86164.1 ^ 2 / (2 * 3.14159265) * (t / 8.034e37) * 3.15576e9 * 1000

theorem day_lengthening : (2.08 : ℝ) < dayRate (moonTorque recession) ∧ dayRate (moonTorque recession) < 2.11 := by
  obtain ⟨a, b⟩ := moon_torque
  have e : dayRate (moonTorque recession) = moonTorque recession * (86164.1 ^ 2 / (2 * 3.14159265) / 8.034e37 * 3.15576e9 * 1000) := by unfold dayRate; ring
  have c1 : (4.641e-17 : ℝ) < 86164.1 ^ 2 / (2 * 3.14159265) / 8.034e37 * 3.15576e9 * 1000 := by norm_num
  have c2 : (86164.1 : ℝ) ^ 2 / (2 * 3.14159265) / 8.034e37 * 3.15576e9 * 1000 < 4.642e-17 := by norm_num
  rw [e]
  constructor
  · calc (2.08 : ℝ) < 4.49e16 * 4.641e-17 := by norm_num
      _ < moonTorque recession * (86164.1 ^ 2 / (2 * 3.14159265) / 8.034e37 * 3.15576e9 * 1000) := by
        apply mul_lt_mul'' a c1 <;> norm_num
  · calc moonTorque recession * (86164.1 ^ 2 / (2 * 3.14159265) / 8.034e37 * 3.15576e9 * 1000) < 4.53e16 * 4.642e-17 := by
          apply mul_lt_mul'' b c2
          · linarith
          · norm_num
      _ < 2.11 := by norm_num

theorem day_outside_error_bar : ¬ (pm 1.78 0.03).mem (dayRate (moonTorque recession)) := by
  obtain ⟨a, b⟩ := day_lengthening
  rintro ⟨h1, h2⟩
  dsimp only [pm] at h2
  linarith

end

end WikiPhysics.TorqueBasics
