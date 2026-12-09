import WikiPhysics.Basic

/-!
# History of classical mechanics — the Moon's period from Newton's gravity

* Experimental axiom: sidereal month 27.321661 ± 0.000001 d.
* Theory: Kepler's third law in Newton's form, T = 2π √(a³/(G(M+m))), with GM⊕ = 398600.4418 km³/s²,
  m/M = 0.0123000371 and a = 384399 km, corrected for the mean radial solar tide: T ≈ T_K (1 + m²/4),
  m = 27.321661/365.256363. The neglected terms are of order m³ T ≈ 0.011 d, which is the *theory* bar used
  in `lunar_theory_within_error_bar` (the measured bar itself is far smaller).
* Excluded at that bar: Kepler without the solar tide (27.2845 d) and without the Moon's mass (27.452 d).
* Worked numbers: Galileo's odd-number rule and Huygens's seconds pendulum g/π².
-/

namespace WikiPhysics.HistoryOfClassicalMechanics

axiom Tsid : ℝ
axiom Tsid_measured : (pm 27.321661 0.000001).mem Tsid

noncomputable def kepler (mu : ℝ) : ℝ := 2 * Real.pi * Real.sqrt (384399 ^ 3 / (398600.4418 * mu)) / 86400

noncomputable def tide : ℝ := 1 + (27.321661 / 365.256363) ^ 2 / 4

noncomputable def lunar : ℝ := kepler 1.0123000371 * tide

lemma sqrt_bounds : 375188.7 < Real.sqrt (384399 ^ 3 / (398600.4418 * 1.0123000371)) ∧
    Real.sqrt (384399 ^ 3 / (398600.4418 * 1.0123000371)) < 375188.9 := by
  constructor
  · apply Real.lt_sqrt_of_sq_lt; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma kepler_bounds : 27.28448 < kepler 1.0123000371 ∧ kepler 1.0123000371 < 27.28452 := by
  obtain ⟨s1, s2⟩ := sqrt_bounds
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have m1 := mul_lt_mul'' p1 s1 (by norm_num) (by norm_num)
  have m2 := mul_lt_mul'' p2 s2 (by linarith) (Real.sqrt_nonneg _)
  unfold kepler
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

lemma tide_bounds : 1.001398 < tide ∧ tide < 1.001400 := by
  unfold tide; constructor <;> norm_num

lemma lunar_bounds : 27.3226 < lunar ∧ lunar < 27.3228 := by
  obtain ⟨k1, k2⟩ := kepler_bounds
  obtain ⟨t1, t2⟩ := tide_bounds
  have m1 := mul_lt_mul'' k1 t1 (by norm_num) (by norm_num)
  have m2 := mul_lt_mul'' k2 t2 (by linarith) (by linarith)
  unfold lunar
  constructor <;> nlinarith

/-- With the solar-tide correction, the prediction lies inside the theory bar m³T ≈ 0.011 d. -/
theorem lunar_theory_within_error_bar : (pm 27.321661 0.011).mem lunar := by
  obtain ⟨l1, l2⟩ := lunar_bounds
  constructor
  · change (27.321661:ℝ) - 0.011 ≤ lunar; linarith
  · change lunar ≤ (27.321661:ℝ) + 0.011; linarith

/-- Prediction and measurement differ by less than 0.0012 d (1.7 min). -/
theorem lunar_agreement : |lunar - Tsid| < 0.0012 := by
  obtain ⟨l1, l2⟩ := lunar_bounds
  obtain ⟨h1, h2⟩ := Tsid_measured
  change (27.321661:ℝ) - 0.000001 ≤ Tsid at h1
  change Tsid ≤ (27.321661:ℝ) + 0.000001 at h2
  rw [abs_lt]; constructor <;> linarith

theorem kepler_without_tide_excluded : ¬ (pm 27.321661 0.011).mem (kepler 1.0123000371) := by
  obtain ⟨_, k2⟩ := kepler_bounds
  rintro ⟨h, _⟩
  change (27.321661:ℝ) - 0.011 ≤ _ at h
  linarith

theorem without_moon_mass_excluded : ¬ (pm 27.321661 0.011).mem (kepler 1) := by
  have s : 377489 < Real.sqrt (384399 ^ 3 / (398600.4418 * 1)) := by
    apply Real.lt_sqrt_of_sq_lt; norm_num
  have p1 := Real.pi_gt_d6
  have m1 := mul_lt_mul'' p1 s (by norm_num) (by norm_num)
  have k : 27.45 < kepler 1 := by
    unfold kepler; rw [lt_div_iff₀ (by norm_num)]; nlinarith
  rintro ⟨_, h⟩
  change _ ≤ (27.321661:ℝ) + 0.011 at h
  linarith

/-- Galileo: the distance covered in the n-th unit of time is 2n − 1. -/
theorem odd_numbers (n : ℕ) : (n + 1) ^ 2 - n ^ 2 = 2 * n + 1 := by
  apply Nat.sub_eq_of_eq_add; ring

/-- Huygens's seconds pendulum: 9.80665/π² is between 0.9936 and 0.9937 m. -/
theorem seconds_pendulum : 0.9936 < 9.80665 / Real.pi ^ 2 ∧ 9.80665 / Real.pi ^ 2 < 0.9937 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hp : 0 < Real.pi ^ 2 := by positivity
  have m1 := mul_lt_mul'' p1 p1 (by norm_num) (by norm_num)
  have m2 := mul_lt_mul'' p2 p2 (by linarith) (by linarith)
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

end WikiPhysics.HistoryOfClassicalMechanics
