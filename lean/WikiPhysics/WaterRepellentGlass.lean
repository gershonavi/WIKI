import WikiPhysics.Basic

/-!
# Water-repellent glass — contact angle, roughness and the sliding of drops

* Experimental axiom: the standard atomic weight of hydrogen (of the water being repelled),
  which CIAAW/IUPAC gives as the interval [1.00784, 1.00811]. Honest note: the interval reflects
  natural variation of deuterium in terrestrial hydrogen, not a measurement uncertainty.
* Within (a consistency check of the representative composition and AME masses, not an
  independent measurement): 0.999885·m(¹H) + 0.000115·m(²H) = 1.007941.
* Excluded: pure ¹H (1.007825 — just below the interval), ²H, and the value 1.01.
* Calculations: Wenzel's law r·cos θ for θ = 105° and r = 1.3; Cassie–Baxter
  f_s(cos θ + 1) − 1 for f_s = 0.3 and θ = 110°; the spherical-cap volume factor (2+c)(1−c)²
  for θ = 110°; Furmidge's sliding condition for a 20 µL drop (sin α ≈ 0.31, α ≈ 18.6°).
-/

namespace WikiPhysics.WaterRepellentGlass

def hBar : Bar := ⟨1.00784, 1.00811⟩

axiom arH : ℝ
axiom ciaaw_hydrogen : hBar.mem arH

def representativeMean : ℝ := 0.999885 * 1.00782503 + 0.000115 * 2.01410178

theorem representative_mean_within_error_bar : hBar.mem representativeMean := by
  unfold representativeMean hBar Bar.mem; constructor <;> norm_num

theorem abundances_sum_to_one : (0.999885 : ℝ) + 0.000115 = 1 := by norm_num

theorem pure_h1_excluded : ¬ hBar.mem (1.00782503 : ℝ) := by
  unfold hBar Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem deuterium_excluded : ¬ hBar.mem (2.01410178 : ℝ) := by
  unfold hBar Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem value_1_01_excluded : ¬ hBar.mem (1.01 : ℝ) := by
  unfold hBar Bar.mem; rintro ⟨_, h⟩; norm_num at h

/-- Wenzel: with cos 105° = −0.2588 and r = 1.3, cos θ* = −0.33644 (θ* ≈ 109.7°). -/
theorem wenzel : (1.3 : ℝ) * (-0.2588) = -0.33644 := by norm_num

/-- Cassie–Baxter: with cos 110° = −0.3420 and f_s = 0.3, cos θ* = −0.8026 (θ* ≈ 143°). -/
theorem cassie : (0.3 : ℝ) * (-0.3420 + 1) - 1 = -0.8026 := by norm_num

/-- Spherical cap with θ = 110° (c = −0.342): (2 + c)(1 − c)² is 2.98–2.99. -/
theorem cap_factor :
    (2.98 : ℝ) < (2 - 0.342) * (1 + 0.342) ^ 2 ∧ ((2 - 0.342) * (1 + 0.342) ^ 2 : ℝ) < 2.99 := by
  constructor <;> norm_num

/-- Furmidge, 20 µL drop, base width 3.4886 mm, θ_r = 100°, θ_a = 115°
(cos θ_r − cos θ_a = 0.24897): sin α between 0.31 and 0.32. -/
theorem furmidge :
    (0.31 : ℝ) < 0.072 * 3.4886e-3 * 0.24897 / (2e-5 * 9.81) ∧
    (0.072 * 3.4886e-3 * 0.24897 / (2e-5 * 9.81) : ℝ) < 0.32 := by
  constructor <;> norm_num

end WikiPhysics.WaterRepellentGlass
