import WikiPhysics.Basic

/-!
# Net force — כוח שקול

* No experimental axiom: definitions, algebra and worked numbers. g = 9.81 and the friction and drag
  coefficients are plain inputs.
* `parallelogram`: |F₁ + F₂|² = F₁² + F₂² + 2F₁F₂ cos θ. `between`: it lies between (F₁−F₂)² and (F₁+F₂)².
* `internal_cancel`: for two particles the internal forces drop out: m₁a₁ + m₂a₂ = F₁ + F₂.
* `boxes`: the two-box example. `crate`: normal force, friction and net force (√3/2 bounded).
* `slope_balance`: sin θ − μ cos θ = 0 iff tan θ = μ (cos θ ≠ 0). `sagging`: 2T sin θ = W.
* `lift`, `skydiver`, `bend`, `disc`: worked numbers. `dam`, `dam_moment`: the integrals of the water pressure.
* Not proved: the centre-of-mass theorem for N bodies, the two-cable lamp, the terminal approach in time.
-/

namespace WikiPhysics.NetForceArticle

noncomputable section

theorem parallelogram (F1 F2 t : ℝ) :
    (F1 + F2 * Real.cos t) ^ 2 + (F2 * Real.sin t) ^ 2 =
      F1 ^ 2 + F2 ^ 2 + 2 * F1 * F2 * Real.cos t := by
  have h := Real.sin_sq_add_cos_sq t
  linear_combination F2 ^ 2 * h

theorem between (F1 F2 t : ℝ) (h1 : 0 ≤ F1) (h2 : 0 ≤ F2) :
    (F1 - F2) ^ 2 ≤ F1 ^ 2 + F2 ^ 2 + 2 * F1 * F2 * Real.cos t ∧
    F1 ^ 2 + F2 ^ 2 + 2 * F1 * F2 * Real.cos t ≤ (F1 + F2) ^ 2 := by
  have hp : 0 ≤ F1 * F2 := mul_nonneg h1 h2
  have a := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos t) hp
  have b := mul_le_mul_of_nonneg_left (Real.cos_le_one t) hp
  constructor <;> linarith

theorem right_angle : (30 : ℝ) ^ 2 + 40 ^ 2 = 50 ^ 2 := by norm_num

theorem internal_cancel (m1 m2 a1 a2 F1 F2 f : ℝ) (h1 : m1 * a1 = F1 + f) (h2 : m2 * a2 = F2 + -f) :
    m1 * a1 + m2 * a2 = F1 + F2 := by linarith

theorem boxes (a T : ℝ) (h1 : 3 * a = 10 - T) (h2 : 2 * a = T) : a = 2 ∧ T = 4 := by
  constructor <;> linarith

theorem crate : (50.0 : ℝ) < 100 * (Real.sqrt 3 / 2) - 0.25 * (20 * 9.81 - 100 * (1 / 2)) ∧
    100 * (Real.sqrt 3 / 2) - 0.25 * (20 * 9.81 - 100 * (1 / 2)) < (50.1 : ℝ) := by
  have h1 : (1.732 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 3 < (1.7321 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

theorem slope_balance (t mu : ℝ) (hc : Real.cos t ≠ 0) :
    Real.sin t - mu * Real.cos t = 0 ↔ Real.tan t = mu := by
  rw [Real.tan_eq_sin_div_cos, div_eq_iff hc]
  constructor <;> intro h <;> linarith

theorem sagging (T W s : ℝ) (hs : s ≠ 0) (h : 2 * T * s = W) : T = W / (2 * s) := by
  rw [eq_div_iff (by simpa using hs)]; linarith

theorem lift : (70 : ℝ) * (9.81 + 2) = 826.7 ∧ (70 : ℝ) * (9.81 - 2) = 546.7 := by
  constructor <;> norm_num

theorem skydiver : (0.42 : ℝ) * 43.2 ^ 2 < 80 * 9.81 ∧ 80 * 9.81 < (0.42 : ℝ) * 43.3 ^ 2 := by
  constructor <;> norm_num

theorem bend : (1200 : ℝ) * 15 ^ 2 / 50 = 5400 ∧ (19.8 : ℝ) ^ 2 < 0.8 * 9.81 * 50 ∧
    (0.8 : ℝ) * 9.81 * 50 < 19.9 ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem disc : (1 / 2 : ℝ) * 0.5 * 0.8 ^ 2 = 0.16 ∧ (2 : ℝ) * 0.6 / 0.16 = 7.5 ∧ (2 : ℝ) / 0.5 = 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem dam (k H : ℝ) : (∫ d in (0 : ℝ)..H, k * d) = 1 / 2 * k * H ^ 2 := by
  rw [intervalIntegral.integral_const_mul, integral_id]; ring

theorem dam_moment (k H : ℝ) : (∫ d in (0 : ℝ)..H, k * d ^ 2) = 1 / 3 * k * H ^ 3 := by
  rw [intervalIntegral.integral_const_mul, integral_pow]; push_cast; ring

theorem dam_number : (1 / 2 : ℝ) * 1000 * 9.81 * 10 * 4 ^ 2 = 784800 := by norm_num

end

end WikiPhysics.NetForceArticle
