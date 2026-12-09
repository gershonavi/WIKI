import WikiPhysics.Basic

/-!
# Pacific Tsunami Warning Center — a tsunami is a shallow-water wave

* Experimental axiom: first-wave arrival of the 11 March 2011 Tohoku tsunami at Honolulu Harbor,
  7 h 28 min after the earthquake (05:46 UTC → 03:14 HST), read to the minute: 7.4667 ± 0.0167 h
  (PTWC first-arrival table).
* Theory: shallow-water speed c = √(gh) over the 5960 km great-circle path. With a path-mean depth of
  5.0 ± 0.2 km (a theory input, stated in the article) the travel time ranges over 7.33–7.63 h, and the measurement
  lies inside; for h = 5000 m exactly the prediction is 7.475 h.
* Excluded: the speed of sound in water (1.1 h) and the deep-water formula √(gλ/2π) for λ = 200 km (3.0 h).
* Worked numbers: Green's law (5000/10)^{1/4} ≈ 4.7.
-/

namespace WikiPhysics.PacificTsunamiWarningCenter

/-- Travel time in hours. -/
axiom t : ℝ
axiom t_measured : (pm 7.4667 0.0167).mem t

/-- t = d/√(gh)/3600. We work with t² = d²/(g h)/3600². -/
noncomputable def tSq (h : ℝ) : ℝ := (5960e3) ^ 2 / (9.81 * h) / 3600 ^ 2

theorem depth_5000 : (7.47 : ℝ) ^ 2 < tSq 5000 ∧ tSq 5000 < (7.48 : ℝ) ^ 2 := by
  unfold tSq; constructor <;> norm_num

theorem shallow_water_within_error_bar (s : ℝ) (hs : 0 < s) (h : s ^ 2 = tSq 5000) :
    (pm 7.4667 0.0167).mem s := by
  obtain ⟨a, b⟩ := depth_5000
  have l : (7.47 : ℝ) < s := by
    by_contra hc; push_neg at hc
    have : s ^ 2 ≤ 7.47 ^ 2 := pow_le_pow_left₀ hs.le hc 2
    linarith
  have u : s < (7.48 : ℝ) := by
    by_contra hc; push_neg at hc
    have : (7.48:ℝ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by norm_num) hc 2
    linarith
  constructor
  · change (7.4667:ℝ) - 0.0167 ≤ s; linarith
  · change s ≤ (7.4667:ℝ) + 0.0167; linarith

/-- Depth range 4.8–5.2 km brackets the time between 7.33 and 7.63 h (in squares). -/
theorem depth_range : (7.33 : ℝ) ^ 2 < tSq 5200 ∧ tSq 4800 < (7.63 : ℝ) ^ 2 := by
  unfold tSq; constructor <;> norm_num

theorem sound_excluded : ¬ (pm 7.4667 0.0167).mem (5960e3 / 1500 / 3600) := by
  rintro ⟨h1, _⟩; norm_num at h1

/-- Deep-water speed² = gλ/2π for λ = 200 km exceeds 550², so the time is below 5960e3/550/3600 ≈ 3.0 h. -/
theorem deep_water_excluded : ¬ (pm 7.4667 0.0167).mem (5960e3 / 550 / 3600) := by
  rintro ⟨h1, _⟩; norm_num at h1

theorem deep_water_speed : (550 : ℝ) ^ 2 < 9.81 * 2e5 / (2 * Real.pi) := by
  have p2 := Real.pi_lt_d6
  rw [lt_div_iff₀ (by positivity)]; nlinarith

/-- Green's law: (5000/10)^{1/4} between 4.72 and 4.73, i.e. 4.72⁴ < 500 < 4.73⁴. -/
theorem greens_law : (4.72 : ℝ) ^ 4 < 5000 / 10 ∧ (5000 / 10 : ℝ) < 4.73 ^ 4 := by
  constructor <;> norm_num

end WikiPhysics.PacificTsunamiWarningCenter
