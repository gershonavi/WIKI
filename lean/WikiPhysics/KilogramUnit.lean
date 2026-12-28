import WikiPhysics.Basic

/-!
# Kilogram — קילוגרם

* `photon_count`: c²/(h Δν) = 1.47552…·10⁴⁰ from the exact constants. `defines`: the numerical value of h fixes the kilogram.
* `kibble`: mg = I·Bl and U = Bl·v give m g v = U I. `quantum`: with U = n h f/(2e), U' = n' h f'/(2e), R = h/(i e²) the charge cancels.
* `kibble_numbers`, `silicon_sphere`, `prototype`, `buoyancy`, `pound`, `rest_energy`.

**Experimental axioms (published bars):** h = 6.626069934(89)·10⁻³⁴ (NIST-4, 2017) and the 2024 comparison of kilogram realisations, −10.7 ± 6.4 μg.
* `nist_three_sigma`: the exact h of the SI is outside two and inside three standard deviations of that single experiment.
* `comparison_two_sigma`: zero offset lies outside one and inside two standard deviations.
-/

namespace WikiPhysics.KilogramUnit

noncomputable section

/-- in units of 10⁻³⁴ J s -/
axiom hNist : ℝ
axiom hNist_bar : (pm 6.626069934 0.000000089).mem hNist
/-- μg -/
axiom offset2024 : ℝ
axiom offset2024_bar : (pm (-10.7) 6.4).mem offset2024

theorem photon_count : (1.4755e40 : ℝ) < c ^ 2 / (h * 9192631770) ∧ c ^ 2 / (h * 9192631770) < 1.4756e40 := by
  unfold c h; constructor <;> norm_num

theorem defines (k1 k2 : ℝ) (hk : 6.62607015e-34 * k1 = 6.62607015e-34 * k2) : k1 = k2 := by
  have : (6.62607015e-34 : ℝ) ≠ 0 := by norm_num
  exact mul_left_cancel₀ this hk

theorem kibble (m g v I U Bl : ℝ) (h1 : m * g = I * Bl) (h2 : U = Bl * v) : m * g * v = U * I := by rw [h1, h2]; ring

theorem quantum (n n' i f f' hh ee : ℝ) (he : ee ≠ 0) (hh0 : hh ≠ 0) :
    (n * hh * f / (2 * ee)) * (n' * hh * f' / (2 * ee)) * (i * ee ^ 2 / hh) = i * n * n' * f * f' * hh / 4 := by
  field_simp
  ring

theorem kibble_numbers : (0.0140 : ℝ) < 9.81 / 700 ∧ (9.81 : ℝ) / 700 < 0.0141 ∧ (700 : ℝ) * 0.001 = 0.7 := by norm_num

theorem josephson_step : (3.72e-5 : ℝ) < 18e9 * h / (2 * e) ∧ 18e9 * h / (2 * e) < 3.73e-5 := by unfold h e; constructor <;> norm_num

theorem silicon_sphere : (2.152e25 : ℝ) < 8 * 431.02e-6 / (543.0996e-12) ^ 3 ∧ (8 : ℝ) * 431.02e-6 / (543.0996e-12) ^ 3 < 2.153e25 := by constructor <;> norm_num

theorem prototype : (0.99 : ℝ) < Real.pi / 4 * 0.039 ^ 3 * 21500 ∧ Real.pi / 4 * 0.039 ^ 3 * 21500 < 1.01 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor <;> nlinarith

theorem buoyancy : (9.41e-5 : ℝ) < 1.2 * (1 / 8000 - 1 / 21500) ∧ (1.2 : ℝ) * (1 / 8000 - 1 / 21500) < 9.42e-5 := by constructor <;> norm_num

theorem spring_scale : (0.994 : ℝ) < 9.78 / 9.83 ∧ (9.78 : ℝ) / 9.83 < 0.996 := by constructor <;> norm_num

theorem pound : (69.8 : ℝ) < 154 * 0.45359237 ∧ (154 : ℝ) * 0.45359237 < 69.9 := by constructor <;> norm_num

theorem rest_energy : (8.98e16 : ℝ) < c ^ 2 ∧ c ^ 2 < 8.99e16 := by unfold c; constructor <;> norm_num

theorem nist_three_sigma : 6.626069934 + 2 * 0.000000089 < (6.62607015 : ℝ) ∧ (6.62607015 : ℝ) < 6.626069934 + 3 * 0.000000089 := by constructor <;> norm_num

theorem nist_outside_error_bar : ¬ (pm 6.626069934 0.000000089).mem 6.62607015 := by
  dsimp only [Bar.mem, pm]; intro hh; have := hh.2; norm_num at this

theorem comparison_two_sigma : (-10.7 : ℝ) + 6.4 < 0 ∧ (0 : ℝ) < -10.7 + 2 * 6.4 := by constructor <;> norm_num

end

end WikiPhysics.KilogramUnit
