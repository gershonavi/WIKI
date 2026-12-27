import WikiPhysics.Basic

/-!
# Four-velocity — ארבע-מהירות

Units with c = 1 (velocities as fractions of c), signature (+,−,−,−).

* `norm_general`: if `γ² (1 − β²) = 1` then `γ² − (γβ)² = 1`, i.e. `U·U = c²`.
* `example_06`: β = 0.6 gives γ = 1.25 (γ²(1 − β²) = 1) and U = (1.25, 0.75) with norm 1.
* `boost_example`: boosting U = (5/3, 4/3) (β = 0.8) by β = 0.6 gives U′ = (13/12, 5/12),
  with norm 1 and three-velocity 5/13 = (0.8 − 0.6)/(1 − 0.48).
* `velocity_addition`: for any boost, `U′¹/U′⁰ = (u − v)/(1 − u v)` (the γ factors cancel).
* `hyperbolic_orthogonal`, `hyperbolic_norms`: for hyperbolic motion `U = (cosh s, sinh s)`,
  `A = α (sinh s, cosh s)`: `U·A = 0`, `U·U = 1`, `A·A = −α²`.
* `relative_speed_example`: two particles at ±0.6 have `U₁·U₂ = 1.5625·1.36 = 2.125 = 17/8`,
  and a relative speed 15/17 gives exactly that γ.
* `doppler_example`: the Doppler factor for an approaching source at 0.6 is `√(1.6/0.4) = 2`.
* `static_observer`: a static observer at r = 3 r_s has `U^t = 1/√(1 − 1/3)` between 1.2247 and 1.2248.
* `one_year_rapidity`: proper acceleration g = 9.81 m/s² for one proper year gives rapidity
  `gτ/c` between 1.032 and 1.033 (exact c, Julian year).
* **Experimental axiom** `muon_lab_lifetime`: the lifetime of muons stored at γ ≈ 29.33 in the CERN
  muon storage ring (Bailey et al., 1977), ≈ 64.4 µs. Values from memory; the bar [64.3, 64.5] µs
  is **ours**. `muon_within_error_bar`: `γ τ₀` with τ₀ = 2.19698 µs (also from memory) lies in it.
-/

namespace WikiPhysics.FourVelocity

noncomputable section

def dot (a0 a1 b0 b1 : ℝ) : ℝ := a0 * b0 - a1 * b1

theorem norm_general (γ β : ℝ) (h : γ ^ 2 * (1 - β ^ 2) = 1) : dot γ (γ * β) γ (γ * β) = 1 := by
  unfold dot; nlinarith [h]

theorem example_06 : (1.25 : ℝ) ^ 2 * (1 - 0.6 ^ 2) = 1 ∧ dot 1.25 0.75 1.25 0.75 = 1 ∧
    (1.25 : ℝ) * 0.6 = 0.75 := by
  unfold dot; refine ⟨by norm_num, by norm_num, by norm_num⟩

def boost0 (γ β u0 u1 : ℝ) : ℝ := γ * (u0 - β * u1)
def boost1 (γ β u0 u1 : ℝ) : ℝ := γ * (u1 - β * u0)

theorem boost_example :
    boost0 1.25 0.6 (5 / 3) (4 / 3) = 13 / 12 ∧ boost1 1.25 0.6 (5 / 3) (4 / 3) = 5 / 12 ∧
    dot (13 / 12) (5 / 12) (13 / 12) (5 / 12) = 1 ∧ ((5 : ℝ) / 12) / (13 / 12) = 5 / 13 ∧
    ((0.8 : ℝ) - 0.6) / (1 - 0.8 * 0.6) = 5 / 13 := by
  unfold boost0 boost1 dot; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem velocity_addition (γv γu u v : ℝ) (hv : γv ≠ 0) (hu : γu ≠ 0) (h : 1 - v * u ≠ 0) :
    boost1 γv v γu (γu * u) / boost0 γv v γu (γu * u) = (u - v) / (1 - u * v) := by
  unfold boost0 boost1
  have h' : 1 - u * v ≠ 0 := by rwa [mul_comm]
  rw [div_eq_div_iff (by
    have : γv * (γu - v * (γu * u)) = γv * γu * (1 - v * u) := by ring
    rw [this]; exact mul_ne_zero (mul_ne_zero hv hu) h) h']
  ring

theorem hyperbolic_orthogonal (α s : ℝ) :
    dot (Real.cosh s) (Real.sinh s) (α * Real.sinh s) (α * Real.cosh s) = 0 := by
  unfold dot; ring

theorem hyperbolic_norms (α s : ℝ) :
    dot (Real.cosh s) (Real.sinh s) (Real.cosh s) (Real.sinh s) = 1 ∧
    dot (α * Real.sinh s) (α * Real.cosh s) (α * Real.sinh s) (α * Real.cosh s) = -α ^ 2 := by
  have h := Real.cosh_sq_sub_sinh_sq s
  unfold dot; constructor <;> nlinarith [h]

theorem relative_speed_example :
    dot 1.25 0.75 1.25 (-0.75) = 17 / 8 ∧ (1.25 : ℝ) ^ 2 * (1 + 0.6 * 0.6) = 17 / 8 ∧
    ((17 : ℝ) / 8) ^ 2 * (1 - (15 / 17) ^ 2) = 1 ∧ ((0.6 : ℝ) + 0.6) / (1 + 0.6 * 0.6) = 15 / 17 := by
  unfold dot; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem doppler_example : Real.sqrt ((1 + 0.6) / (1 - 0.6)) = 2 := by
  rw [show ((1 : ℝ) + 0.6) / (1 - 0.6) = 2 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem static_observer :
    (1.2247 : ℝ) < 1 / Real.sqrt (1 - 1 / 3) ∧ 1 / Real.sqrt (1 - 1 / 3) < 1.2248 := by
  have e : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
  rw [e]
  have hs : 0 < Real.sqrt (2 / 3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have h1 : Real.sqrt (2 / 3 : ℝ) < 1 / 1.2247 := by
    rw [show (1 : ℝ) / 1.2247 = Real.sqrt ((1 / 1.2247) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : 1 / 1.2248 < Real.sqrt (2 / 3 : ℝ) := by
    rw [show (1 : ℝ) / 1.2248 = Real.sqrt ((1 / 1.2248) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor
  · rw [lt_div_iff₀ hs]; nlinarith
  · rw [div_lt_iff₀ hs]; nlinarith

theorem one_year_rapidity :
    (1.032 : ℝ) < 9.81 * (365.25 * 86400) / 299792458 ∧
    9.81 * (365.25 * 86400) / 299792458 < (1.033 : ℝ) := by
  constructor <;> norm_num

/-- Muon lifetime in the lab at γ ≈ 29.33 (CERN storage ring, 1977), µs; value from memory, bar ours. -/
axiom muon_lab_lifetime : ℝ
axiom muon_lab_lifetime_bar : (64.3 : ℝ) ≤ muon_lab_lifetime ∧ muon_lab_lifetime ≤ 64.5

theorem muon_within_error_bar : (64.3 : ℝ) ≤ 29.327 * 2.19698 ∧ 29.327 * 2.19698 ≤ (64.5 : ℝ) := by
  constructor <;> norm_num

theorem muon_close_to_measured : |29.327 * 2.19698 - muon_lab_lifetime| ≤ 0.14 := by
  have h := muon_lab_lifetime_bar
  rw [abs_le]; constructor <;> nlinarith [h.1, h.2]

end

end WikiPhysics.FourVelocity
