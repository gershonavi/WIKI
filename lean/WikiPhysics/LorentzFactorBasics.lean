import Mathlib

/-!
# Lorentz factor — פקטור לורנץ

* `light_clock`: (cT)² = (cτ)² + (vT)² with |v| < c gives T² = τ²/(1 − v²/c²).
* `three_four_five`: γ(0.6) = 1.25 and γ(0.8) = 5/3, exactly (through γ²(1 − β²) = 1).
* `velocity_addition`: (1 − β²)(1 + β₁β₂)² = (1 − β₁²)(1 − β₂²) for β = (β₁ + β₂)/(1 + β₁β₂).
* `rapidity`: cosh²η(1 − tanh²η) = 1.
* `cern_within_error_bar`: γτ₀ = 29.33 × 2.19698 µs agrees with the lifetime of circulating muons measured in 1977
  (axiom: 64.378 ± 0.026 µs, published bar, value from memory) within 0.12 µs; the wider bar is OURS (γ is rounded).
* `no_dilation_excluded`: 2.197 µs is far outside.
* `electron_1MeV`, `lhc`, `gps`, `muon_mountain`: the remaining numbers.
* `gamma_from_light`: ct' = g(c−v)t and ct = g(c+v)t' force g² = c²/(c²−v²).
* `gamma_from_momentum`: γ²(1−β²) = 1 gives 1 + (γβ)² = γ²; `doppler`: γ(1+β) = 1/(γ(1−β)).
* `star_trip`, `doubling`, `synchrotron`, `lhc_radius`: the added worked examples.
-/

namespace WikiPhysics.LorentzFactorBasics

noncomputable section

theorem light_clock (c v T τ : ℝ) (hc : 0 < c) (hv : v ^ 2 < c ^ 2) (h : (c * T) ^ 2 = (c * τ) ^ 2 + (v * T) ^ 2) :
    T ^ 2 = τ ^ 2 / (1 - v ^ 2 / c ^ 2) := by
  have hc2 : (0 : ℝ) < c ^ 2 := by positivity
  have e : 1 - v ^ 2 / c ^ 2 = (c ^ 2 - v ^ 2) / c ^ 2 := by rw [sub_div, div_self hc2.ne']
  have hd : c ^ 2 - v ^ 2 ≠ 0 := by linarith
  rw [e, div_div_eq_mul_div, eq_div_iff hd]
  linear_combination h

theorem three_four_five :
    (1.25 : ℝ) ^ 2 * (1 - 0.6 ^ 2) = 1 ∧ ((5 : ℝ) / 3) ^ 2 * (1 - 0.8 ^ 2) = 1 := by norm_num

theorem velocity_addition (b₁ b₂ : ℝ) (h : 1 + b₁ * b₂ ≠ 0) :
    (1 - ((b₁ + b₂) / (1 + b₁ * b₂)) ^ 2) * (1 + b₁ * b₂) ^ 2 = (1 - b₁ ^ 2) * (1 - b₂ ^ 2) := by
  have h1 : ((b₁ + b₂) / (1 + b₁ * b₂)) ^ 2 * (1 + b₁ * b₂) ^ 2 = (b₁ + b₂) ^ 2 := by
    rw [← mul_pow, div_mul_cancel₀ _ h]
  rw [sub_mul, h1]; ring

theorem addition_example : (1.25 : ℝ) ^ 2 * (1 + 0.6 * 0.6) = 17 / 8 ∧ ((17 : ℝ) / 8) ^ 2 * (1 - (15 / 17) ^ 2) = 1 := by
  norm_num

theorem rapidity (η : ℝ) : Real.cosh η ^ 2 - Real.sinh η ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq η

/-- lifetime of muons circulating in the CERN storage ring, µs -/
axiom ringLifetime : ℝ
axiom ringLifetime_bar : |ringLifetime - 64.378| ≤ 0.026

theorem cern_within_error_bar : |29.33 * 2.19698 - ringLifetime| ≤ 0.12 := by
  have h := abs_le.mp ringLifetime_bar
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

theorem no_dilation_excluded : 60 < |2.19698 - ringLifetime| := by
  have h := abs_le.mp ringLifetime_bar
  rw [lt_abs]
  right
  linarith [h.1]

theorem electron_1MeV :
    (2.956 : ℝ) < 1 + 1 / 0.511 ∧ 1 + 1 / 0.511 < (2.957 : ℝ) ∧
      (0.941 : ℝ) ^ 2 < 1 - 1 / 2.956 ^ 2 ∧ 1 - 1 / 2.957 ^ 2 < (0.942 : ℝ) ^ 2 := by norm_num

theorem lhc : (7247 : ℝ) < 6800 / 0.93827 ∧ (6800 : ℝ) / 0.93827 < 7248 ∧
    (9.5e-9 : ℝ) < 1 / (2 * 7247.4 ^ 2) ∧ (1 : ℝ) / (2 * 7247.4 ^ 2) < 9.6e-9 := by norm_num

theorem gps : (7.2 : ℝ) < 1 / 2 * (3874 / 299792458) ^ 2 * 86400 * 1e6 ∧
    (1 : ℝ) / 2 * (3874 / 299792458) ^ 2 * 86400 * 1e6 < 7.22 := by constructor <;> norm_num

theorem muon_mountain :
    (2.91 : ℝ) < 1907 / (0.994 * 2.998e8 * 2.197e-6) ∧ (1907 : ℝ) / (0.994 * 2.998e8 * 2.197e-6) < 2.92 ∧
      (9.14 : ℝ) ^ 2 < 1 / (1 - 0.994 ^ 2) ∧ 1 / (1 - 0.994 ^ 2) < (9.15 : ℝ) ^ 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem gamma_from_light (c v t t' g : ℝ) (ht : t ≠ 0) (ht' : t' ≠ 0) (hcv : c ^ 2 - v ^ 2 ≠ 0)
    (h1 : c * t' = g * (c - v) * t) (h2 : c * t = g * (c + v) * t') : g ^ 2 = c ^ 2 / (c ^ 2 - v ^ 2) := by
  have h3 : (c * t') * (c * t) = (g * (c - v) * t) * (g * (c + v) * t') := by rw [h1, h2]
  have h4 : (t * t') * (g ^ 2 * (c ^ 2 - v ^ 2)) = (t * t') * c ^ 2 := by linear_combination -h3
  have h5 := mul_left_cancel₀ (mul_ne_zero ht ht') h4
  rw [eq_div_iff hcv]; exact h5

theorem gamma_from_momentum (g b : ℝ) (h : g ^ 2 * (1 - b ^ 2) = 1) : 1 + (g * b) ^ 2 = g ^ 2 := by
  linear_combination -h

theorem doppler (g b : ℝ) (h : g ^ 2 * (1 - b ^ 2) = 1) (hn : g * (1 - b) ≠ 0) : g * (1 + b) = 1 / (g * (1 - b)) := by
  rw [eq_div_iff hn]; linear_combination h

theorem star_trip : (4 : ℝ) / 0.8 = 5 ∧ (5 : ℝ) / (5 / 3) = 3 ∧ (4 : ℝ) * 0.6 / 0.8 = 3 ∧ (1.25 : ℝ) * 1.6 = 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem doubling : (0.866 : ℝ) ^ 2 < 1 - 1 / 2 ^ 2 ∧ (1 : ℝ) - 1 / 2 ^ 2 < 0.8661 ^ 2 := by
  constructor <;> norm_num

theorem synchrotron : (5870 : ℝ) < 3000 / 0.511 ∧ (3000 : ℝ) / 0.511 < 5871 := by constructor <;> norm_num

theorem lhc_radius : (2800 : ℝ) < 7000 / (0.299792458 * 8.33) ∧ (7000 : ℝ) / (0.299792458 * 8.33) < 2805 := by
  constructor <;> norm_num

end

end WikiPhysics.LorentzFactorBasics
