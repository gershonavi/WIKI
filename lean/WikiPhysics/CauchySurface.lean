import WikiPhysics.Basic

/-!
# Cauchy surface (משטח קושי)

**No experimental axiom**: Cauchy surfaces are a notion of Lorentzian geometry.

Checks of the article's examples (units with `c = 1`):
* `traveler`: the time function `τ = 1 h + x/(40 mph)` puts Brooklyn (5 miles) at 1:07.5;
  reaching both events would need `5/(7.5/60) = 40 mph > 20 mph`;
* `hyperboloid_not_cauchy`: the uniformly accelerated worldline `x² − t² = 1/4` never meets
  the spacelike hyperboloid `t² − x² = 1`, so the hyperboloid is not a Cauchy surface;
* `hyperboloid_spacelike`: its slope `|x|/√(1+x²)` is `< 1`;
* `diamond`: for `|x| + |t| ≤ 1` the backward/forward light-cone interval `[x−|t|, x+|t|]` lies
  in the initial segment `[−1, 1]` — the domain of dependence of the segment is the diamond;
* `dalembert_support`: if the initial profile `f` vanishes outside `[−1,1]`, then the
  d'Alembert solution `(f(x+t)+f(x−t))/2` vanishes wherever `|x| > 1 + |t|`;
* `dalembert_sine`: `(sin(x+t) + sin(x−t))/2 = sin x cos t`;
* `gr_degrees_of_freedom`: `(6 + 6) − 4 − 4 = 2·2` (two polarisations, each with a value
  and a velocity).
-/

namespace WikiPhysics.CauchySurface

theorem traveler : (5:ℝ) / (7.5 / 60) = 40 ∧ (20:ℝ) < 40 := by constructor <;> norm_num

theorem hyperboloid_not_cauchy (t x : ℝ) (h1 : x ^ 2 - t ^ 2 = 1 / 4) : t ^ 2 - x ^ 2 ≠ 1 := by
  intro h2; linarith

theorem hyperboloid_spacelike (x : ℝ) : |x| / Real.sqrt (1 + x ^ 2) < 1 := by
  have hpos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [div_lt_one hpos]
  have : |x| = Real.sqrt (x ^ 2) := (Real.sqrt_sq_eq_abs x).symm
  rw [this]
  exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)

theorem diamond (t x : ℝ) (h : |x| + |t| ≤ 1) : -1 ≤ x - |t| ∧ x + |t| ≤ 1 := by
  have hx := abs_le.mp (le_refl |x|)
  constructor
  · have := neg_abs_le x; linarith
  · have := le_abs_self x; linarith

theorem dalembert_support (f : ℝ → ℝ) (hf : ∀ y, 1 < |y| → f y = 0) (t x : ℝ)
    (hx : 1 + |t| < |x|) : (f (x + t) + f (x - t)) / 2 = 0 := by
  have h1 : 1 < |x + t| := by
    have := abs_sub_abs_le_abs_sub x (-t)
    simp only [sub_neg_eq_add, abs_neg] at this
    linarith
  have h2 : 1 < |x - t| := by
    have := abs_sub_abs_le_abs_sub x t
    linarith
  rw [hf _ h1, hf _ h2]; norm_num

theorem dalembert_sine (t x : ℝ) : (Real.sin (x + t) + Real.sin (x - t)) / 2 = Real.sin x * Real.cos t := by
  rw [Real.sin_add, Real.sin_sub]; ring

theorem gr_degrees_of_freedom : ((6:ℕ) + 6) - 4 - 4 = 2 * 2 := by norm_num

end WikiPhysics.CauchySurface
