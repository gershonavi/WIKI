import WikiPhysics.Basic

/-!
# Projectile (גוף נזרק)

* **Kinematics** (no air): y(t) = U sinθ·t − g t²/2 vanishes again at T = 2U sinθ/g; the peak height
  from v_y² = (U sinθ)² − 2gy is H = (U sinθ)²/(2g); the range is U cosθ·T = U² sin 2θ/g.
* **Complementary angles** θ and 90° − θ give the same range.
* **Football kick** 25 m/s at 30°: T = 25/9.81 ∈ (2.548, 2.549) s, H = 625/(4·19.62) ∈ (7.96, 7.97) m,
  R = 625·(√3/2)/9.81 ∈ (55.1, 55.2) m.
* **Shot put** from h = 2.1 m at v = 13.7 m/s: the optimal range (v/g)·√(v² + 2gh) lies between 21.12 and
  21.14 m (optimal angle ≈ 42.2°, not 45°).
* **Drag vs weight** for a baseball at 40 m/s (ρ = 1.2, C_d = 0.35, A = 4.26·10⁻³ m², m = 0.145 kg):
  ½ρC_dAv² ∈ (1.43, 1.44) N against mg ∈ (1.42, 1.43) N — drag is as large as gravity.
-/

namespace WikiPhysics.Projectile

open Real

theorem lands_at_T (U g θ : ℝ) (hg : g ≠ 0) :
    U * sin θ * (2 * U * sin θ / g) - g * (2 * U * sin θ / g) ^ 2 / 2 = 0 := by
  first | (field_simp; ring) | field_simp

theorem peak_height (U g θ H : ℝ) (hg : g ≠ 0) (h : 0 = (U * sin θ) ^ 2 - 2 * g * H) :
    H = (U * sin θ) ^ 2 / (2 * g) := by
  rw [eq_div_iff (by simpa using hg)]; linarith

theorem range_formula (U g θ : ℝ) :
    U * cos θ * (2 * U * sin θ / g) = U ^ 2 * sin (2 * θ) / g := by
  rw [sin_two_mul]; ring

theorem complementary (θ : ℝ) : sin (2 * (π / 2 - θ)) = sin (2 * θ) := by
  rw [show 2 * (π / 2 - θ) = π - 2 * θ by ring, sin_pi_sub]

theorem football : (2.548 : ℝ) < 2 * 25 * (1 / 2) / 9.81 ∧ 2 * 25 * (1 / 2) / (9.81 : ℝ) < 2.549 ∧
    (7.96 : ℝ) < 25 ^ 2 * (1 / 2) ^ 2 / (2 * 9.81) ∧ (25 : ℝ) ^ 2 * (1 / 2) ^ 2 / (2 * 9.81) < 7.97 := by
  norm_num

theorem football_range : (55.1 : ℝ) < 25 ^ 2 * (Real.sqrt 3 / 2) / 9.81 ∧ (25 : ℝ) ^ 2 * (Real.sqrt 3 / 2) / 9.81 < 55.2 := by
  have l : (1.7320 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have u : Real.sqrt 3 < 1.7321 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

theorem shot_put : (21.12 : ℝ) < 13.7 / 9.81 * Real.sqrt (13.7 ^ 2 + 2 * 9.81 * 2.1) ∧
    13.7 / 9.81 * Real.sqrt ((13.7 : ℝ) ^ 2 + 2 * 9.81 * 2.1) < 21.14 := by
  have l : (15.128 : ℝ) < Real.sqrt (13.7 ^ 2 + 2 * 9.81 * 2.1) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have u : Real.sqrt ((13.7 : ℝ) ^ 2 + 2 * 9.81 * 2.1) < 15.13 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> nlinarith

theorem baseball_drag : (1.43 : ℝ) < 1 / 2 * 1.2 * 0.35 * 4.26e-3 * 40 ^ 2 ∧ 1 / 2 * 1.2 * 0.35 * 4.26e-3 * (40 : ℝ) ^ 2 < 1.44 ∧
    (1.42 : ℝ) < 0.145 * 9.81 ∧ (0.145 : ℝ) * 9.81 < 1.43 := by norm_num

end WikiPhysics.Projectile
