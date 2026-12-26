import WikiPhysics.Basic

/-!
# Refraction of sound (שבירת קול)

**No experimental axiom.** The file checks the worked examples:
* Snell's law `sin θ₁/c₁ = sin θ₂/c₂`; critical angle air → water: `sin θ_c = 343/1480`,
  between 0.2317 and 0.2318 (`θ_c ≈ 13.4°`);
* normal-incidence intensity transmission air → water `T = 4Z₁Z₂/(Z₁ + Z₂)²` with
  `Z₁ = 413`, `Z₂ = 1.48 × 10⁶ Pa s/m`: between 0.00111 and 0.00112 (about −29.5 dB);
* `T` is symmetric in `Z₁, Z₂` and never exceeds 1 (`4ab ≤ (a + b)²`);
* SOFAR channel: rays leaving the axis (`c = 1480 m/s`) at angles with
  `cos θ ≥ 1480/1520` stay trapped; `1480/1520` lies between 0.9736 and 0.9737.
-/

namespace WikiPhysics.SoundRefraction

theorem critical_air_water : (0.2317:ℝ) < 343 / 1480 ∧ (343:ℝ) / 1480 < 0.2318 := by
  constructor <;> norm_num

theorem transmission_air_water : (0.00111:ℝ) < 4 * 413 * 1.48e6 / (413 + 1.48e6) ^ 2 ∧
    4 * 413 * (1.48e6:ℝ) / (413 + 1.48e6) ^ 2 < 0.00112 := by
  constructor <;> norm_num

theorem transmission_symmetric (a b : ℝ) : 4 * a * b / (a + b) ^ 2 = 4 * b * a / (b + a) ^ 2 := by ring

theorem transmission_le_one (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 4 * a * b / (a + b) ^ 2 ≤ 1 := by
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg (a - b)]

theorem sofar : (0.9736:ℝ) < 1480 / 1520 ∧ (1480:ℝ) / 1520 < 0.9737 := by
  constructor <;> norm_num

end WikiPhysics.SoundRefraction
