import Mathlib

/-!
# Radioactive contamination — זיהום רדיואקטיבי

* `specific_activity_from_half_life`: the measured Cs-137 half-life gives 3.19 to 3.23 · 10¹² Bq/g;
  `goiania_mass`: 50.9 TBq is 15.7 to 16.0 g; `ground_mass`: 37 kBq is 11.4 to 11.6 ng.
* `dpm_unit`: 1 dpm/cm² is 166.6 to 166.7 Bq/m².
* `iodine_equals_caesium`: 2^4.3 < 1760/85 < 2^4.4, written with integer powers, so the I-131 and Cs-137
  activities cross after 34.4 to 35.3 days (Cs-137 taken constant).
* `forty_years`: x³ = 2⁻⁴ holds for an x between 0.396 and 0.398; `ten_half_lives`.
* `effective_half_life`: the formula, with the values for I-131, Cs-137 and tritiated water.
* `decays_integral`: A/l (1 - exp(-l t)) is an antiderivative of A exp(-l t).
* `thyroid_within_error_bar`: the simple model gives the adult thyroid dose per ingested Bq of I-131.
* `wipe`, `washing`, `ground_dose`: the worked numbers.

Experimental axioms.
* Half-life of Cs-137, 30.08 ± 0.09 years (published evaluation, quoted from memory).
* Thyroid dose coefficient 4.3e-7 Sv/Bq, from memory, bar ± 0.2e-7 ours. It is a standard computed by
  a more detailed metabolic model, not a direct measurement.
Not proved: the exponential-integral formula for the ground plane (only its arithmetic is checked).
-/

namespace WikiPhysics.RadioactiveContamination

noncomputable section

open Real

def NA : ℝ := 6.02214076e23
def year : ℝ := 3.15576e7

axiom Tcs : ℝ
/-- half-life of Cs-137 in years; published bar -/
axiom Tcs_bar : |Tcs - 30.08| ≤ 0.09

/-- activity of one gram of Cs-137 -/
def aCs : ℝ := Real.log 2 * NA / (Tcs * year * 136.907)

theorem specific_activity_from_half_life : (3.19e12 : ℝ) < aCs ∧ aCs < (3.23e12 : ℝ) := by
  have b := abs_le.mp Tcs_bar
  have l : (29.99 : ℝ) ≤ Tcs := by linarith [b.1]
  have u : Tcs ≤ (30.17 : ℝ) := by linarith [b.2]
  have a1 := Real.log_two_gt_d9
  have a2 := Real.log_two_lt_d9
  have q : 0 < Tcs := by linarith
  have p : 0 < Tcs * year * 136.907 := by unfold year; positivity
  unfold aCs
  constructor
  · rw [lt_div_iff₀ p]; unfold NA year; linarith
  · rw [div_lt_iff₀ p]; unfold NA year; linarith

theorem goiania_mass : (15.7 : ℝ) < 50.9e12 / aCs ∧ 50.9e12 / aCs < (16.0 : ℝ) := by
  obtain ⟨l, u⟩ := specific_activity_from_half_life
  have p : 0 < aCs := by linarith
  constructor
  · rw [lt_div_iff₀ p]; linarith
  · rw [div_lt_iff₀ p]; linarith

theorem ground_mass : (11.4e-9 : ℝ) < 37000 / aCs ∧ 37000 / aCs < (11.6e-9 : ℝ) := by
  obtain ⟨l, u⟩ := specific_activity_from_half_life
  have p : 0 < aCs := by linarith
  constructor
  · rw [lt_div_iff₀ p]; linarith
  · rw [div_lt_iff₀ p]; linarith

theorem dpm_unit : (166.6 : ℝ) < 1 / 60 * 1e4 ∧ (1 : ℝ) / 60 * 1e4 < (166.7 : ℝ) := by
  constructor <;> norm_num

theorem iodine_equals_caesium : (2 : ℝ) ^ 43 < (1760 / 85) ^ 10 ∧
    ((1760 : ℝ) / 85) ^ 10 < 2 ^ 44 := by constructor <;> norm_num

theorem crossing_days : (34.4 : ℝ) < 4.3 * 8.02 ∧ (4.4 : ℝ) * 8.02 < 35.3 := by
  constructor <;> norm_num

theorem forty_years : (0.396 : ℝ) ^ 3 < 1 / 2 ^ 4 ∧ (1 : ℝ) / 2 ^ 4 < 0.398 ^ 3 := by
  constructor <;> norm_num

theorem ten_half_lives : ((1 : ℝ) / 2) ^ 10 = 1 / 1024 := by norm_num

/-- adding the two rates gives T = ab/(a+b) -/
theorem effective_half_life (a b L : ℝ) (ha : 0 < a) (hb : 0 < b) (hL : 0 < L) :
    L / (L / a + L / b) = a * b / (a + b) := by
  have h1 : a ≠ 0 := ha.ne'
  have h2 : b ≠ 0 := hb.ne'
  have h3 : L ≠ 0 := hL.ne'
  have h4 : a + b ≠ 0 := by positivity
  have e : L / a + L / b = L * (a + b) / (a * b) := by
    rw [div_add_div _ _ h1 h2]; congr 1; ring
  rw [e, div_div_eq_mul_div, mul_div_mul_left _ _ h3]

theorem iodine_effective : (7.28 : ℝ) < 8.02 * 80 / (8.02 + 80) ∧
    (8.02 : ℝ) * 80 / (8.02 + 80) < (7.30 : ℝ) := by constructor <;> norm_num

theorem caesium_effective : (108 : ℝ) < 10987 * 110 / (10987 + 110) ∧
    (10987 : ℝ) * 110 / (10987 + 110) < (109 : ℝ) := by constructor <;> norm_num

theorem tritium_effective : (9.9 : ℝ) < 4500 * 10 / (4500 + 10) ∧
    (4500 : ℝ) * 10 / (4500 + 10) < (10 : ℝ) := by constructor <;> norm_num

theorem decays_integral (A l t : ℝ) (hl : l ≠ 0) :
    HasDerivAt (fun s => A / l * (1 - Real.exp (-l * s))) (A * Real.exp (-l * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ => -l * s) (-l) t := by
    simpa using (hasDerivAt_id t).const_mul (-l)
  have h := ((h1.exp).const_sub 1).const_mul (A / l)
  convert h using 1
  have e : A / l * -(Real.exp (-l * t) * -l) = A * Real.exp (-l * t) * (l / l) := by ring
  rw [e, div_self hl, mul_one]

/-- dose to the thyroid per ingested becquerel: uptake 0.3, 0.19 MeV per decay, 20 g -/
def thyroidDose : ℝ :=
  0.3 * (8.02 * 80 / (8.02 + 80)) * 86400 * (0.19e6 * 1.602176634e-19) / 0.020 / Real.log 2

axiom doseCoeff : ℝ
/-- standard thyroid dose coefficient of I-131 for adults; our bar -/
axiom doseCoeff_bar : |doseCoeff - 4.3e-7| ≤ 0.2e-7

theorem thyroid_value : (4.12e-7 : ℝ) < thyroidDose ∧ thyroidDose < (4.18e-7 : ℝ) := by
  have a1 := Real.log_two_gt_d9
  have a2 := Real.log_two_lt_d9
  have p : 0 < Real.log 2 := by linarith
  unfold thyroidDose
  constructor
  · rw [lt_div_iff₀ p]; norm_num; linarith
  · rw [div_lt_iff₀ p]; norm_num; linarith

/-- the model value lies inside the bar of the standard -/
theorem thyroid_within_error_bar : |thyroidDose - 4.3e-7| ≤ 0.2e-7 := by
  obtain ⟨l, u⟩ := thyroid_value
  rw [abs_le]; constructor <;> linarith

theorem thyroid_vs_standard : |thyroidDose - doseCoeff| < 0.4e-7 := by
  obtain ⟨l, u⟩ := thyroid_value
  have b := abs_le.mp doseCoeff_bar
  rw [abs_lt]; constructor <;> linarith [b.1, b.2]

theorem wipe : (1.66 : ℝ) < (330 - 30) / 60 / (0.3 * 0.1 * 100) ∧
    ((330 : ℝ) - 30) / 60 / (0.3 * 0.1 * 100) < (1.67 : ℝ) := by constructor <;> norm_num

def left (F R f : ℝ) (n : ℕ) : ℝ := F + R * (1 - f) ^ n

theorem washing : left 300 700 0.9 1 = 370 ∧ left 300 700 0.9 2 = 307 ∧
    left 300 700 0.9 3 = 300.7 := by unfold left; refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- arithmetic of the ground dose, with E₁ = 4.10 taken as given: mGy per year -/
theorem ground_dose :
    (0.62e-3 : ℝ) < 3.7 * 0.851 / 2 * 4.10 * 0.662 * 0.0293 * 1.602e-10 * year ∧
    3.7 * 0.851 / 2 * 4.10 * 0.662 * 0.0293 * 1.602e-10 * year < (0.64e-3 : ℝ) := by
  unfold year; constructor <;> norm_num

end

end WikiPhysics.RadioactiveContamination
