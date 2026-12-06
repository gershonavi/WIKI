import WikiPhysics.Basic

/-!
# Temperature measurement — worked numbers

* acoustic gas thermometry: c² = γRT/M; helium at the water triple point: c ≈ 972.5 m/s;
* Pt100 (IEC 60751): R(100 °C) = 100(1 + 3.9083e-3·100 − 5.775e-7·100²) = 138.5055 Ω;
* NTC thermistor 10 kΩ, B = 3950 K: R(0 °C) ≈ 33.6 kΩ (with an exp bound);
* Johnson noise: ⟨V²⟩ = 4k_B T R Δf = 1.657 × 10⁻¹³ V² (300 K, 1 kΩ, 10 kHz);
* Wien peaks λ_max = b/T: 1.932 μm (1500 K), 502 nm (5772 K), 1.063 mm (2.7255 K);
* Galen's mixture: 1 kg ice at 0 °C + 1 kg water at 100 °C → (4.19·100 − 334)/(2·4.19) ≈ 10.1 °C;
* Pitre et al. (LNE 2017), acoustic thermometry of ⁴He: k = 1.380 648 78(83) × 10⁻²³ J/K. The exact SI
  value lies inside the bar; Newton's isothermal sound speed (c² = RT/M) would read k off by γ = 5/3: excluded.
-/

namespace WikiPhysics.TemperatureMeasurement

theorem helium_sound : (972.4 : ℝ) ^ 2 < 5 / 3 * 8.314462618 * 273.16 / 4.002602e-3 ∧
    5 / 3 * 8.314462618 * 273.16 / 4.002602e-3 < (972.6 : ℝ) ^ 2 := by
  constructor <;> norm_num

theorem pt100 : (100 : ℝ) * (1 + 3.9083e-3 * 100 - 5.775e-7 * 100 ^ 2) = 138.5055 := by norm_num

/-- Inverse Pt100: R = 110 Ω ↔ T ≈ 25.684 °C (the quadratic is satisfied to 10⁻⁴ Ω). -/
theorem pt100_inverse : |(100 : ℝ) * (1 + 3.9083e-3 * 25.684 - 5.775e-7 * 25.684 ^ 2) - 110| < 1e-3 := by
  rw [abs_lt]; constructor <;> norm_num

/-- B(1/273.15 − 1/298.15) ∈ (1.2125, 1.2126). -/
theorem ntc_exponent : (1.2125 : ℝ) < 3950 * (1 / 273.15 - 1 / 298.15) ∧
    (3950 : ℝ) * (1 / 273.15 - 1 / 298.15) < 1.2126 := by
  constructor <;> norm_num

theorem johnson : 4 * kB * 300 * 1e3 * 1e4 = (1.6567788e-13 : ℝ) := by
  unfold kB; norm_num

theorem wien : (1.9318 : ℝ) < 2897.771955 / 1500 ∧ (2897.771955 : ℝ) / 1500 < 1.9319 ∧
    (0.5020 : ℝ) < 2897.771955 / 5772 ∧ (2897.771955 : ℝ) / 5772 < 0.5021 ∧
    (1063.2 : ℝ) < 2897.771955 / 2.7255 ∧ (2897.771955 : ℝ) / 2.7255 < 1063.3 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Energy balance for Galen's mixture: ice melts (334) and warms to T; water cools 100 → T. -/
theorem galen (T : ℝ) (h : 334 + 4.19 * T = 4.19 * (100 - T)) : (10.14 : ℝ) < T ∧ T < 10.15 := by
  constructor <;> linarith

/-- Pitre et al. 2017: k = 1.38064878(83) × 10⁻²³ J/K. -/
axiom k_exp : ℝ
axiom k_measured : (pm 1.38064878e-23 0.00000083e-23).mem k_exp

theorem SI_value_within_error_bar : (pm 1.38064878e-23 0.00000083e-23).mem kB := by
  unfold kB; constructor <;> norm_num

theorem isothermal_excluded : ¬ (pm 1.38064878e-23 0.00000083e-23).mem (kB * 5 / 3) := by
  unfold kB; rintro ⟨h1, h2⟩; revert h1 h2; norm_num

end WikiPhysics.TemperatureMeasurement
