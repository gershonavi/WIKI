import WikiPhysics.Basic

/-!
# 1982 Bukit Merah radioactive pollution — thorium activity, dose rates and a leukaemia cluster

* Experimental axiom: the half-life of thorium-232, T½ = (1.40 ± 0.01)·10¹⁰ years (NNDC /
  ENSDF evaluation).
* Within: the specific activity of ²³²Th, A = ln 2 · N_A/(M · T½), lies between 4.04 and 4.11 kBq/g
  for every T½ in the bar (ln 2 supplied as the hypothesis 0.6931 < l < 0.6932;
  N_A/M = 2.5952–2.5953·10²¹ per gram; one year = 3.15576·10⁷ s). This propagates the bar.
* Excluded: the specific activity of ²³⁸U (about 12.4 kBq/g) and zero.
* Calculations: ICRP public limit 1 mSv/year as an hourly rate; 88× and 800× that limit;
  expected leukaemia cases 11 000 · 5 · 5·10⁻⁵ = 2.75; Poisson P(N ≥ 8) via the complement
  (its first eight terms); 80 000 barrels of 200 L.
-/

namespace WikiPhysics.BukitMerah1982

axiom halfLifeTh232 : ℝ
axiom nndc_th232 : (pm 1.40e10 0.01e10).mem halfLifeTh232

/-- Specific activity of ²³²Th in Bq/g, for T in the bar: between 4.04·10³ and 4.11·10³. -/
theorem activity_within_error_bar (l T : ℝ) (hl : 0.6931 < l ∧ l < 0.6932)
    (hT : (pm 1.40e10 0.01e10).mem T) :
    4.04e3 ≤ l * 2.5952e21 / (T * 3.15576e7) ∧ l * 2.5953e21 / (T * 3.15576e7) ≤ 4.11e3 := by
  unfold pm Bar.mem at hT
  obtain ⟨h1, h2⟩ := hl
  obtain ⟨h3, h4⟩ := hT
  have hpos : (0:ℝ) < T * 3.15576e7 := by nlinarith
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith

theorem uranium_activity_excluded : ¬ (4.04e3 ≤ (12.4e3 : ℝ) ∧ (12.4e3 : ℝ) ≤ 4.11e3) := by
  rintro ⟨_, h⟩; norm_num at h

theorem zero_activity_excluded : ¬ (4.04e3 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 4.11e3) := by
  rintro ⟨h, _⟩; norm_num at h

/-- 1 mSv per year is 1000/8766 µSv per hour, between 0.114 and 0.115. -/
theorem limit_hourly : (0.114 : ℝ) < 1000 / 8766 ∧ (1000 / 8766 : ℝ) < 0.115 := by
  constructor <;> norm_num

/-- 88 × limit ≈ 10.04 µSv/h; 800 × limit ≈ 91.26 µSv/h. -/
theorem sam_level : (10.03 : ℝ) < 88 * 1000 / 8766 ∧ (88 * 1000 / 8766 : ℝ) < 10.04 := by
  constructor <;> norm_num
theorem expert_level : (91.26 : ℝ) < 800 * 1000 / 8766 ∧ (800 * 1000 / 8766 : ℝ) < 91.27 := by
  constructor <;> norm_num

/-- Expected leukaemia cases: 11 000 people · 5 years · 5 per 100 000 per year = 2.75. -/
theorem expected_cases : (11000 : ℝ) * 5 * 5e-5 = 2.75 := by norm_num

/-- Poisson with mean 2.75: Σ_{k<8} μᵏ/k! (to be multiplied by e^(−μ)) — the partial sum is
15.5277… and e^(−2.75) ≈ 0.063928, giving P(N < 8) ≈ 0.99265; stated here for the partial sum. -/
theorem poisson_partial_sum :
    (15.52 : ℝ) < 1 + 2.75 + 2.75 ^ 2 / 2 + 2.75 ^ 3 / 6 + 2.75 ^ 4 / 24 + 2.75 ^ 5 / 120
      + 2.75 ^ 6 / 720 + 2.75 ^ 7 / 5040 ∧
    (1 + 2.75 + 2.75 ^ 2 / 2 + 2.75 ^ 3 / 6 + 2.75 ^ 4 / 24 + 2.75 ^ 5 / 120
      + 2.75 ^ 6 / 720 + 2.75 ^ 7 / 5040 : ℝ) < 15.53 := by
  constructor <;> norm_num

/-- 80 000 barrels of 200 litres hold 16 000 m³. -/
theorem barrels : (80000 : ℝ) * 0.2 = 16000 := by norm_num

end WikiPhysics.BukitMerah1982
