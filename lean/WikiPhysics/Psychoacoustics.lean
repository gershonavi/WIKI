import WikiPhysics.Basic

/-!
# Psychoacoustics — פסיכואקוסטיקה

Checks of the derivations and worked numbers in the article.

* `beats`: `cos 2x + cos 2y = 2 cos(x − y) cos(x + y)`; `difference_tone`: the product-to-sum identity;
* `sixty_db`: 10^(60/20) = 1000 and 20 µPa·1000 = 20 mPa;
* `threshold_displacement`: `20e-6/(413·2π·1000)` lies in (7.6, 7.8) pm;
* `ear_canal`: c/(4L) = 3430 Hz;
* `stevens_doubling`: 10^0.3 is 2 to within 0.5 %, via its tenth power (1.995¹⁰ < 10³ < 1.996¹⁰);
* `sone_values`: 2^((P−40)/10) = 4 and 8 for 60 and 70 phon; `equal_band`: 4.9¹⁰ and 2²³ (63 phon);
* `weber_one_db`: 10^0.1 lies between 1.258 and 1.260;
* `missing_fundamental`: gcd(800, 1000, 1200) = 200; `period_common`: 4, 5, 6 whole cycles in 5 ms;
  `pitch_shift`: the mean of 840/4, 1040/5, 1240/6 lies in (208, 208.5);
* `woodworth_max`: (a/c)(π/2 + 1) ∈ (655, 657) µs; `woodworth_one_degree` ∈ (8.8, 9.0) µs;
  `low_frequency_one_degree`: (3a/c)·(π/180) ∈ (13.2, 13.5) µs (small-angle value);
  `phase_ambiguity`: 1/(2·656 µs) ∈ (762, 763) Hz;
* `cd_bitrate`, `mp3_ratio`, `bits_needed`.

**No experimental axiom.** The perceptual thresholds quoted (1–2° minimum audible angle, 0.5 dB, 3.6 Hz) are
rounded, listener-dependent values with no published uncertainty in the sources used, so the file makes no
comparison with a measurement. The Terhardt, mel and Bark formulas are empirical fits, quoted, not derived.
-/

namespace WikiPhysics.Psychoacoustics

open Real

noncomputable section

theorem beats (x y : ℝ) :
    Real.cos (2 * x) + Real.cos (2 * y) = 2 * Real.cos (x - y) * Real.cos (x + y) := by
  rw [Real.cos_sub, Real.cos_add, Real.cos_two_mul, Real.cos_two_mul]
  have h1 := Real.sin_sq_add_cos_sq x
  have h2 := Real.sin_sq_add_cos_sq y
  have e1 : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by linarith
  have e2 : Real.sin y ^ 2 = 1 - Real.cos y ^ 2 := by linarith
  have e : 2 * (Real.cos x * Real.cos y + Real.sin x * Real.sin y)
      * (Real.cos x * Real.cos y - Real.sin x * Real.sin y)
      = 2 * (Real.cos x ^ 2 * Real.cos y ^ 2 - Real.sin x ^ 2 * Real.sin y ^ 2) := by ring
  rw [e, e1, e2]; ring

theorem difference_tone (x y : ℝ) :
    2 * Real.cos x * Real.cos y = Real.cos (x - y) + Real.cos (x + y) := by
  rw [Real.cos_sub, Real.cos_add]; ring

theorem sixty_db : (10 : ℝ) ^ 3 = 1000 ∧ (20e-6 : ℝ) * 1000 = 20e-3 := by constructor <;> norm_num

theorem threshold_displacement :
    7.6e-12 < 20e-6 / (413 * (2 * π * 1000)) ∧ 20e-6 / (413 * (2 * π * 1000)) < 7.8e-12 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp : (0 : ℝ) < 413 * (2 * π * 1000) := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem ear_canal : (343 : ℝ) / (4 * 0.025) = 3430 := by norm_num

theorem stevens_doubling : (1.995 : ℝ) ^ 10 < 10 ^ 3 ∧ (10 : ℝ) ^ 3 < 1.996 ^ 10 := by
  constructor <;> norm_num

theorem sone_values : (2 : ℝ) ^ ((60 - 40) / 10 : ℕ) = 4 ∧ (2 : ℝ) ^ ((70 - 40) / 10 : ℕ) = 8 := by
  constructor <;> norm_num

/-- 2^(2.3): 4.9¹⁰ < 2²³ < 4.95¹⁰. -/
theorem equal_band : (4.9 : ℝ) ^ 10 < 2 ^ 23 ∧ (2 : ℝ) ^ 23 < 4.95 ^ 10 := by
  constructor <;> norm_num

theorem weber_one_db : (1.258 : ℝ) ^ 10 < 10 ∧ (10 : ℝ) < 1.26 ^ 10 := by
  constructor <;> norm_num

theorem missing_fundamental : Nat.gcd (Nat.gcd 800 1000) 1200 = 200 := by decide

theorem period_common :
    (800 : ℝ) * (1 / 200) = 4 ∧ (1000 : ℝ) * (1 / 200) = 5 ∧ (1200 : ℝ) * (1 / 200) = 6 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem pitch_shift :
    208 < ((840 : ℝ) / 4 + 1040 / 5 + 1240 / 6) / 3 ∧ ((840 : ℝ) / 4 + 1040 / 5 + 1240 / 6) / 3 < 208.5 := by
  constructor <;> norm_num

theorem woodworth_max :
    655e-6 < (0.0875 : ℝ) / 343 * (π / 2 + 1) ∧ (0.0875 : ℝ) / 343 * (π / 2 + 1) < 657e-6 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor <;> nlinarith

theorem woodworth_one_degree :
    8.8e-6 < 2 * (0.0875 : ℝ) / 343 * (π / 180) ∧ 2 * (0.0875 : ℝ) / 343 * (π / 180) < 9.0e-6 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor <;> nlinarith

theorem low_frequency_one_degree :
    13.2e-6 < 3 * (0.0875 : ℝ) / 343 * (π / 180) ∧ 3 * (0.0875 : ℝ) / 343 * (π / 180) < 13.5e-6 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor <;> nlinarith

theorem phase_ambiguity :
    762 < (1 : ℝ) / (2 * 656e-6) ∧ (1 : ℝ) / (2 * 656e-6) < 763 := by
  constructor <;> norm_num

theorem cd_bitrate : (2 : ℝ) * 44100 * 16 = 1411200 := by norm_num

theorem mp3_ratio :
    11.0 < (1411200 : ℝ) / 128000 ∧ (1411200 : ℝ) / 128000 < 11.1 ∧
    1.45 < 16 / ((1411200 : ℝ) / 128000) ∧ 16 / ((1411200 : ℝ) / 128000) < 1.46 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem bits_needed : 2.1 < (13 : ℝ) / 6.02 ∧ (13 : ℝ) / 6.02 < 2.2 := by
  constructor <;> norm_num

theorem echo_delay : 8.7e-3 < (3 : ℝ) / 343 ∧ (3 : ℝ) / 343 < 8.8e-3 := by constructor <;> norm_num

end

end WikiPhysics.Psychoacoustics
