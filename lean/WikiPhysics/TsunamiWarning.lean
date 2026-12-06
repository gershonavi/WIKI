import WikiPhysics.Basic

/-!
# Tsunami warning system — the speed of a tsunami across the ocean

* Experimental axiom: 2011 Tōhoku tsunami beam-formed on 17 deep ocean-bottom pressure stations off
  Southern California (Okal, Pure Appl. Geophys. 178, 4969 (2021)): phase velocity 184 m/s at 5 mHz
  (T = 200 s) over ~4 km depth. The paper gives no ±; the ±5 m/s used here is our estimate from the
  spread of its 3 mHz and 5 mHz beams relative to dispersion theory — a consistency check.
* Theory: ω² = g k tanh(kh); to first order in kh, c = √(gh) (1 − (kh)²/6), with kh = 2πh/(cT):
  c ≈ √(gh) − (2πh/T)²/(6√(gh)) = 184.8 m/s (the full relation gives 184.7) — inside.
* Excluded: non-dispersive shallow-water √(gh) = 198.1 m/s, and the deep-water formula gT/2π = 312 m/s.
* Worked numbers: √(gh) at 6000, 4000, 100 m; Chile 1960 mean speed; seismic vs tsunami arrival; Green's
  law amplification 400^{1/4}; DART pressure signal of a 1 cm wave.
-/

namespace WikiPhysics.TsunamiWarning

/-- Okal 2021: c(5 mHz) = 184 m/s; bar ±5 m/s (our estimate). -/
axiom c_tohoku : ℝ
axiom c_tohoku_measured : (pm 184 5).mem c_tohoku

theorem sqrt_gh_4000 : 198.09 < Real.sqrt (9.81 * 4000) ∧ Real.sqrt (9.81 * 4000) < 198.1 := by
  constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

/-- First dispersive correction: c = s − (2πh/T)²/(6s) with h = 4000, T = 200, s = √(gh). -/
theorem dispersive_within_error_bar (s : ℝ) (hs1 : 198.09 < s) (hs2 : s < 198.1) :
    (pm 184 5).mem (s - (2 * Real.pi * 4000 / 200) ^ 2 / (6 * s)) := by
  have p1 := Real.pi_gt_d6; have p2 := Real.pi_lt_d6
  have hpos : 0 < 6 * s := by linarith
  have q1 : (2 * 3.141592 * 4000 / 200 : ℝ) ^ 2 < (2 * Real.pi * 4000 / 200) ^ 2 := by
    apply pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
  have q2 : (2 * Real.pi * 4000 / 200) ^ 2 < (2 * 3.141593 * 4000 / 200 : ℝ) ^ 2 := by
    apply pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
  have d1 : (2 * Real.pi * 4000 / 200) ^ 2 / (6 * s) < 13.3 := by
    rw [div_lt_iff₀ hpos]; nlinarith
  have d2 : 13.2 < (2 * Real.pi * 4000 / 200) ^ 2 / (6 * s) := by
    rw [lt_div_iff₀ hpos]; nlinarith
  constructor
  · change (184 : ℝ) - 5 ≤ _; linarith
  · change _ ≤ (184 : ℝ) + 5; linarith

theorem nondispersive_excluded (s : ℝ) (hs1 : 198.09 < s) : ¬ (pm 184 5).mem s := by
  rintro ⟨_, h2⟩; change s ≤ (184 : ℝ) + 5 at h2; linarith

theorem deep_water_excluded (pi_val : ℝ) (hp : pi_val < 3.1416) (hp0 : 0 < pi_val) :
    ¬ (pm 184 5).mem (9.81 * 200 / (2 * pi_val)) := by
  have : (300 : ℝ) < 9.81 * 200 / (2 * pi_val) := by
    rw [lt_div_iff₀ (by linarith)]; nlinarith
  rintro ⟨_, h2⟩; change 9.81 * 200 / (2 * pi_val) ≤ (184 : ℝ) + 5 at h2; linarith

theorem chile_1960 : 187.6 < (10000e3 : ℝ) / (14.8 * 3600) ∧ (10000e3 : ℝ) / (14.8 * 3600) < 187.7 := by
  constructor <;> norm_num

theorem arrivals : (10000e3 : ℝ) / 4000 = 2500 ∧ (20000 : ℝ) / 4000 = 5 := by
  constructor <;> norm_num

/-- Green's law A ∝ h^{-1/4}: x⁴ = 4000/10 ⇒ 4.47 < x < 4.48. -/
theorem greens_law (x : ℝ) (hx : 0 < x) (h4 : x ^ 4 = 4000 / 10) : 4.47 < x ∧ x < 4.48 := by
  constructor
  · by_contra h; push_neg at h
    have := pow_le_pow_left₀ hx.le h 4; norm_num at this; linarith
  · by_contra h; push_neg at h
    have := pow_le_pow_left₀ (by norm_num) h 4; norm_num at this; linarith

theorem dart_signal : (1025 : ℝ) * 9.81 * 0.01 = 100.5525 ∧ (1025 : ℝ) * 9.81 * 4000 = 40221000 := by
  constructor <;> norm_num

end WikiPhysics.TsunamiWarning
