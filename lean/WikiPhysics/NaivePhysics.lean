import WikiPhysics.Basic

/-!
# Naïve physics (פיזיקה נאיבית)

Checks of the textbook counter-examples to folk-physics beliefs.

* "What goes up must come down": escape speed √(2GM/R) from the Earth is 11.18–11.19 km/s.
* "Suction pulls": the highest column a pump can lift is P/ρg = 101325/(1000·9.80665) ≈ 10.33 m.
* "A dropped object falls straight down": on the rotating Earth it lands east of the plumb line by
  Δx = ⅓ωgt³cos λ. For Reich's 158.5 m shaft at Freiberg (λ = 50.9°): about 27.6 mm.
  Reich (1831) measured 28.4 mm (bar ±4 mm, our estimate of his scatter): the prediction is inside,
  "straight down" (0) is excluded.
* "Heavier bodies fall faster": MICROSCOPE (2022) η(Ti, Pt) = (−1.5 ± 2.3 ± 1.5) × 10⁻¹⁵; the
  equivalence principle (η = 0) is inside, any difference ≥ 10⁻¹⁴ is excluded.
-/

namespace WikiPhysics.NaivePhysics

open Real

theorem escape_speed :
    11180 < √(2 * 6.674e-11 * 5.972e24 / 6.371e6) ∧ √(2 * 6.674e-11 * 5.972e24 / 6.371e6) < 11190 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem suction_limit : 10.33 < (101325 : ℝ) / (1000 * 9.80665) ∧ (101325 : ℝ) / (1000 * 9.80665) < 10.34 := by
  constructor <;> norm_num

/-- Time of fall t² = 2h/g, deflection (1/3)ω g t³ cos λ = (1/3)ω g t · (2h/g) cos λ. -/
theorem coriolis_identity (ω g t h c : ℝ) (ht : t ^ 2 = 2 * h / g) :
    1 / 3 * ω * g * t ^ 3 * c = 1 / 3 * ω * g * t * (2 * h / g) * c := by
  rw [show t ^ 3 = t * t ^ 2 by ring, ht]; ring

/-- Numbers for Freiberg: t ∈ (5.684, 5.685) s, cos 50.9° ∈ (0.630, 0.631). -/
theorem reich_prediction (t c : ℝ) (ht1 : 5.684 < t) (ht2 : t < 5.685) (hc1 : 0.630 < c) (hc2 : c < 0.631) :
    0.0275 < 1 / 3 * 7.292e-5 * 9.81 * t ^ 3 * c ∧ 1 / 3 * 7.292e-5 * 9.81 * t ^ 3 * c < 0.0277 := by
  have h3a : 5.684 ^ 3 < t ^ 3 := pow_lt_pow_left₀ ht1 (by norm_num) (by norm_num)
  have h3b : t ^ 3 < 5.685 ^ 3 := pow_lt_pow_left₀ ht2 (by linarith) (by norm_num)
  have hpos : 0 < t ^ 3 := by positivity
  constructor <;> nlinarith

axiom reich : ℝ
axiom reich_bar : (pm 0.0284 0.004).mem reich

theorem coriolis_within_error_bar : (pm 0.0284 0.004).mem 0.0276 := by
  unfold Bar.mem pm; norm_num

theorem straight_down_excluded : ¬ (pm 0.0284 0.004).mem 0 := by
  unfold Bar.mem pm; norm_num

/-! ## Universality of free fall -/

axiom eta : ℝ
/-- Statistical and systematic errors combined in quadrature: √(2.3² + 1.5²) < 2.75. -/
axiom eta_bar : (pm (-1.5e-15) 2.75e-15).mem eta

theorem quadrature : √((2.3 : ℝ) ^ 2 + 1.5 ^ 2) < 2.75 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem equivalence_within_error_bar : (pm (-1.5e-15) 2.75e-15).mem 0 := by
  unfold Bar.mem pm; norm_num

theorem heavier_falls_faster_excluded (x : ℝ) (hx : 1e-14 ≤ |x|) : ¬ (pm (-1.5e-15) 2.75e-15).mem x := by
  unfold Bar.mem pm; intro h
  rcases le_abs'.mp hx with h1 | h1 <;> norm_num at h <;> linarith [h.1, h.2]

/-! ## Worked examples (rule 2א) -/

/-- A ball dropped from 1 m falls for √(2/9.81) s, between 0.451 and 0.452 s. -/
theorem fall_time : (0.451 : ℝ) < Real.sqrt (2 * 1 / 9.81) ∧ Real.sqrt (2 * 1 / 9.81) < 0.452 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Walking at 1.5 m/s, the ball lands between 0.67 and 0.68 m ahead of the release point
    (the "straight down" intuition predicts 0). -/
theorem landing_ahead : (0.67 : ℝ) < 1.5 * Real.sqrt (2 * 1 / 9.81) ∧ 1.5 * Real.sqrt (2 * 1 / 9.81) < 0.68 := by
  obtain ⟨h1, h2⟩ := fall_time
  constructor <;> linarith

end WikiPhysics.NaivePhysics
