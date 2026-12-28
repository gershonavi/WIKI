import WikiPhysics.Basic

/-!
# Emissivity — אמיסיביות

* No experimental axiom: the emissivities are typical literature values taken as given numbers, and the
  atmospheric value 0.78 is fitted to the observed temperature, so `earth` is a consistency check, not a prediction.
* `hemispherical`: ∫₀¹ 2 u^{n+1} du = 2/(n+2). `kirchhoff`: the cavity argument gives α = ε.
* `plates`: ε₁ε₂/(1 − (1−ε₁)(1−ε₂)) = 1/(1/ε₁ + 1/ε₂ − 1).
* `black25`, `window_plain`, `window_lowE`, `thermos`, `body`, `camera`, `collector_*`, `earth`: worked numbers
  (fourth powers are compared, so no roots are needed).
-/

namespace WikiPhysics.EmissivitySurface

noncomputable section

def sig : ℝ := 5.670374e-8

theorem hemispherical (n : ℕ) : (∫ u in (0 : ℝ)..1, 2 * u ^ (n + 1)) = 2 / (n + 2) := by
  rw [intervalIntegral.integral_const_mul, integral_pow]
  push_cast
  simp
  ring

theorem kirchhoff (a ε G B : ℝ) (hB : B ≠ 0) (h1 : a * G = ε * B) (hblack : 1 * G = 1 * B) : a = ε := by
  have hG : G = B := by linarith
  rw [hG] at h1
  exact mul_right_cancel₀ hB h1

theorem plates (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (ha1 : a ≤ 1) :
    a * b / (1 - (1 - a) * (1 - b)) = 1 / (1 / a + 1 / b - 1) := by
  have h1 : 1 - (1 - a) * (1 - b) = a + b - a * b := by ring
  have h2 : 0 < a + b - a * b := by nlinarith
  have h3 : 1 / a + 1 / b - 1 = (a + b - a * b) / (a * b) := by
    have := ha.ne'
    have := hb.ne'
    field_simp
    try ring
  rw [h1, h3, one_div_div]

theorem black25 : (448 : ℝ) < sig * 298.15 ^ 4 ∧ sig * 298.15 ^ 4 < (448.2 : ℝ) := by
  unfold sig; constructor <;> norm_num

theorem window_plain : (93 : ℝ) < 1 / (1 / 0.95 + 1 / 0.95 - 1) * sig * (293.15 ^ 4 - 273.15 ^ 4) ∧
    1 / (1 / 0.95 + 1 / 0.95 - 1) * sig * (293.15 ^ 4 - 273.15 ^ 4) < (94 : ℝ) := by
  unfold sig; constructor <;> norm_num

theorem window_lowE : (4 : ℝ) < 1 / (1 / 0.95 + 1 / 0.04 - 1) * sig * (293.15 ^ 4 - 273.15 ^ 4) ∧
    1 / (1 / 0.95 + 1 / 0.04 - 1) * sig * (293.15 ^ 4 - 273.15 ^ 4) < (4.2 : ℝ) := by
  unfold sig; constructor <;> norm_num

theorem thermos : (6.2 : ℝ) < 1 / (1 / 0.02 + 1 / 0.02 - 1) * sig * (368.15 ^ 4 - 293.15 ^ 4) ∧
    1 / (1 / 0.02 + 1 / 0.02 - 1) * sig * (368.15 ^ 4 - 293.15 ^ 4) < (6.4 : ℝ) := by
  unfold sig; constructor <;> norm_num

theorem body : (139 : ℝ) < 0.98 * sig * (306.15 ^ 4 - 293.15 ^ 4) * 1.8 ∧
    0.98 * sig * (306.15 ^ 4 - 293.15 ^ 4) * 1.8 < (141 : ℝ) := by
  unfold sig; constructor <;> norm_num

theorem camera : (298.8 : ℝ) ^ 4 < 0.05 * 373.15 ^ 4 + 0.95 * 293.15 ^ 4 ∧
    0.05 * 373.15 ^ 4 + 0.95 * 293.15 ^ 4 < (299.1 : ℝ) ^ 4 := by constructor <;> norm_num

theorem collector_black : (397 : ℝ) ^ 4 < 293.15 ^ 4 + 1000 / sig ∧ 293.15 ^ 4 + 1000 / sig < (398.5 : ℝ) ^ 4 := by
  unfold sig; constructor <;> norm_num

theorem collector_selective : (764 : ℝ) ^ 4 < 293.15 ^ 4 + 19 * (1000 / sig) ∧
    293.15 ^ 4 + 19 * (1000 / sig) < (766 : ℝ) ^ 4 := by
  unfold sig; constructor <;> norm_num

theorem earth_balance (e S A x : ℝ) (h : A = x / 2) (hS : S = (1 - e) * x + e * A) : S = (1 - e / 2) * x := by
  rw [hS, h]; ring

theorem earth : (288 : ℝ) ^ 4 < 239 / (sig * (1 - 0.78 / 2)) ∧ 239 / (sig * (1 - 0.78 / 2)) < (288.5 : ℝ) ^ 4 := by
  unfold sig; constructor <;> norm_num

end

end WikiPhysics.EmissivitySurface
