import WikiPhysics.Basic

/-!
# Outgoing longwave radiation (קרינה ארוכת גל יוצאת)

σ = 5.670374419·10⁻⁸ W m⁻² K⁻⁴.
* Effective (emission) temperature: σT⁴ = S(1 − α)/4 with S = 1361 W/m², α = 0.29 ⇒ T ∈ (255, 256) K.
* Surface at 288 K emits σ·288⁴ ∈ (390, 391) W/m².
* Greenhouse effect (2015 budget): 398 − 239 = 159 W/m², i.e. a fraction between 0.399 and 0.400.
* One-layer model: T_s = 2^{1/4}·T_e (2^{1/4} ∈ (1.189, 1.19)); the emissivity that gives 288 K from 255 K is
  ε = 2 − 2(255/288)⁴ ∈ (0.77, 0.78).
* Emission level with lapse rate 6.5 K/km: (288 − 255)/6.5 ∈ (5.07, 5.08) km.
* Planck response 4σT³ at 255 K ∈ (3.76, 3.77) W/m²/K; CO₂ doubling forcing 5.35·ln 2 ∈ (3.70, 3.71) W/m²;
  no-feedback warming between 0.98 and 0.99 K; emission-level rise between 0.15 and 0.16 km.
* Earth's energy imbalance (CERES, last decade): 1.0 ± 0.2 W/m². A balanced planet (0) is excluded, and so is
  the 0.5 W/m² of the first decade of the century. Heat uptake 1 W/m² × 5.1·10¹⁴ m² = 510 TW.
-/

namespace WikiPhysics.OutgoingLongwave

theorem effective_temperature (T : ℝ) (hT : 0 < T) (h : T ^ 4 = 1361 * (1 - 0.29) / 4 / 5.670374419e-8) :
    255 < T ∧ T < 256 := by
  constructor
  · by_contra hn; push_neg at hn
    have := pow_le_pow_left₀ hT.le hn 4
    rw [h] at this; norm_num at this
  · by_contra hn; push_neg at hn
    have := pow_le_pow_left₀ (by norm_num) hn 4
    rw [h] at this; norm_num at this

theorem surface_emission : (390 : ℝ) < 5.670374419e-8 * 288 ^ 4 ∧ 5.670374419e-8 * 288 ^ 4 < (391 : ℝ) := by
  norm_num

theorem greenhouse_effect : (398 : ℝ) - 239 = 159 ∧ (0.399 : ℝ) < 159 / 398 ∧ (159 : ℝ) / 398 < 0.4 := by
  norm_num

theorem fourth_root_two (x : ℝ) (hx : 0 < x) (h : x ^ 4 = 2) : 1.189 < x ∧ x < 1.19 := by
  constructor
  · by_contra hn; push_neg at hn
    have := pow_le_pow_left₀ hx.le hn 4
    rw [h] at this; norm_num at this
  · by_contra hn; push_neg at hn
    have := pow_le_pow_left₀ (by norm_num) hn 4
    rw [h] at this; norm_num at this

theorem layer_emissivity : (0.77 : ℝ) < 2 - 2 * (255 / 288) ^ 4 ∧ 2 - 2 * ((255 : ℝ) / 288) ^ 4 < 0.78 := by
  norm_num

theorem emission_level : (5.07 : ℝ) < (288 - 255) / 6.5 ∧ ((288 : ℝ) - 255) / 6.5 < 5.08 := by norm_num

theorem planck_response : (3.76 : ℝ) < 4 * 5.670374419e-8 * 255 ^ 3 ∧ 4 * 5.670374419e-8 * 255 ^ 3 < (3.77 : ℝ) := by
  norm_num

theorem co2_doubling_forcing : 3.70 < 5.35 * Real.log 2 ∧ 5.35 * Real.log 2 < 3.71 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  constructor <;> nlinarith

theorem no_feedback_warming : 0.98 < 5.35 * Real.log 2 / (4 * 5.670374419e-8 * 255 ^ 3) ∧
    5.35 * Real.log 2 / (4 * 5.670374419e-8 * 255 ^ 3) < 0.99 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have hp : (0 : ℝ) < 4 * 5.670374419e-8 * 255 ^ 3 := by norm_num
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem emission_level_rise : 0.15 < 5.35 * Real.log 2 / (4 * 5.670374419e-8 * 255 ^ 3 * 6.5) ∧
    5.35 * Real.log 2 / (4 * 5.670374419e-8 * 255 ^ 3 * 6.5) < 0.16 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have hp : (0 : ℝ) < 4 * 5.670374419e-8 * 255 ^ 3 * 6.5 := by norm_num
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

axiom EEI : ℝ
axiom EEI_bar : (pm 1.0 0.2).mem EEI

theorem balanced_earth_excluded : ¬ (pm 1.0 0.2).mem 0 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem first_decade_value_excluded : ¬ (pm 1.0 0.2).mem 0.5 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem heat_uptake (x : ℝ) (hx : (pm 1.0 0.2).mem x) : 4e14 < x * 5.1e14 ∧ x * 5.1e14 < 6.2e14 := by
  obtain ⟨h1, h2⟩ := hx
  norm_num at h1 h2
  constructor <;> nlinarith

theorem fraction_of_sunlight (x : ℝ) (hx : (pm 1.0 0.2).mem x) : x / (1361 / 4) < 0.0036 := by
  obtain ⟨h1, h2⟩ := hx
  norm_num at h1 h2
  rw [div_lt_iff₀ (by norm_num)]; linarith

end WikiPhysics.OutgoingLongwave
