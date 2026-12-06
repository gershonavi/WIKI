import WikiPhysics.Basic

/-!
# Radioactive source (מקור רדיואקטיבי)

* **Decay law over whole half-lives.** A(nT) = A₀/2ⁿ: Co-60 after 2 half-lives (≈ 10.5 y) keeps 1/4;
  Ir-192 after 4 half-lives (≈ 295 d) keeps 1/16.
* **Activity of 1 µg of Cs-137.** A = (ln 2 / T½)·N with N = 10⁻⁶/136.907 · N_A and T½ = 30.08 y = 30.08 · 3.15576·10⁷ s:
  between 3.21 and 3.22 MBq.
* **IAEA categories.** A 200 TBq Co-60 teletherapy source over D = 0.03 TBq: A/D = 20000/3 ≥ 1000 (category 1);
  a 37 kBq Am-241 smoke detector over D = 0.06 TBq: A/D < 0.01 (category 5 level, in practice exempt).
* **Shielding and distance.** Five half-value layers: 1/32. Doubling the distance from a point source: 1/4.
-/

namespace WikiPhysics.RadioactiveSource

theorem two_half_lives (A0 : ℝ) : A0 / 2 ^ 2 = A0 / 4 := by norm_num
theorem four_half_lives (A0 : ℝ) : A0 / 2 ^ 4 = A0 / 16 := by norm_num

theorem cs137_microgram :
    (3.21e6 : ℝ) < Real.log 2 / (30.08 * 3.15576e7) * (1e-6 / 136.907 * NA) ∧
    Real.log 2 / (30.08 * 3.15576e7) * (1e-6 / 136.907 * NA) < (3.22e6 : ℝ) := by
  unfold NA
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  constructor
  · rw [div_mul_eq_mul_div, lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_mul_eq_mul_div, div_lt_iff₀ (by norm_num)]; nlinarith

theorem teletherapy_category1 : (1000 : ℝ) ≤ 200 / 0.03 := by norm_num

theorem smoke_detector_category5 : (3.7e4 : ℝ) / 6e10 < 0.01 := by norm_num

theorem five_hvl : ((1 : ℝ) / 2) ^ 5 = 1 / 32 := by norm_num

theorem inverse_square (S : ℝ) : S / (2 : ℝ) ^ 2 = S / 4 := by norm_num

end WikiPhysics.RadioactiveSource
