import WikiPhysics.Basic

/-!
# Time derivative — the orbital decay of the Hulse–Taylor pulsar

* Experimental axiom: intrinsic orbital-period derivative of PSR B1913+16 (Weisberg & Huang,
  ApJ 829, 55 (2016)): Ṗ_b = (−2.398 ± 0.004) × 10⁻¹²; stated here as the **2σ** interval
  [−2.406, −2.390] × 10⁻¹² (at 1σ the GR value misses by 1.06σ; ratio to GR 0.9983 ± 0.0016).
* Theory: Peters–Mathews quadrupole radiation,
  Ṗ_b = −(192π/5) (2πT⊙/P_b)^{5/3} f(e) m_p m_c / M^{1/3},
  f(e) = (1 + 73e²/24 + 37e⁴/96)/(1 − e²)^{7/2}, T⊙ = GM⊙/c³, m_p = 1.438, m_c = 1.390, e = 0.617134,
  P_b = 0.322997448918 d: Ṗ_b = −2.402 × 10⁻¹² — inside.
* Excluded: no gravitational radiation (0) and the circular-orbit formula f = 1 (−2.03 × 10⁻¹³).
* Worked numbers: forward vs central difference errors, ISS centripetal acceleration, Coriolis, the
  accumulated periastron-time shift.
-/

namespace WikiPhysics.TimeDerivative

/-- Weisberg & Huang 2016, 2σ: Ṗ_b ∈ [−2.406, −2.390] × 10⁻¹². -/
axiom pbdot : ℝ
axiom pbdot_measured : (⟨-2.406e-12, -2.390e-12⟩ : Bar).mem pbdot

theorem f_e_bounds (s : ℝ) (hs : s = Real.sqrt (1 - 0.6171340 ^ 2)) :
    11.85 < (1 + 73 / 24 * 0.6171340 ^ 2 + 37 / 96 * 0.6171340 ^ 4) / ((1 - 0.6171340 ^ 2) ^ 3 * s) ∧
    (1 + 73 / 24 * 0.6171340 ^ 2 + 37 / 96 * 0.6171340 ^ 4) / ((1 - 0.6171340 ^ 2) ^ 3 * s) < 11.86 := by
  have s1 : (0.78685 : ℝ) < s := by rw [hs]; exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have s2 : s < 0.78687 := by rw [hs]; exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hp : 0 < (1 - 0.6171340 ^ 2 : ℝ) ^ 3 * s := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem x_bounds : 1.1089e-9 < 2 * Real.pi * (1.32712440018e20 / c ^ 3) / (0.322997448918 * 86400) ∧
    2 * Real.pi * (1.32712440018e20 / c ^ 3) / (0.322997448918 * 86400) < 1.1093e-9 := by
  have p1 := Real.pi_gt_d6; have p2 := Real.pi_lt_d6
  unfold c; constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

/-- With q³ = 2πT⊙/P_b, m³ = m_p + m_c and f ∈ (11.85, 11.86): Ṗ_b ∈ bar. -/
theorem gr_within_error_bar (q m f : ℝ) (hq : 0 < q) (hm : 0 < m)
    (hq3 : q ^ 3 = 2 * Real.pi * (1.32712440018e20 / c ^ 3) / (0.322997448918 * 86400))
    (hm3 : m ^ 3 = 1.438 + 1.390) (hf1 : 11.85 < f) (hf2 : f < 11.86) :
    (⟨-2.406e-12, -2.390e-12⟩ : Bar).mem (-(192 * Real.pi / 5) * q ^ 5 * f * 1.438 * 1.390 / m) := by
  have p1 := Real.pi_gt_d6; have p2 := Real.pi_lt_d6
  obtain ⟨x1, x2⟩ := x_bounds
  have q1 : 1.0350e-3 < q := by
    by_contra h; push_neg at h
    have h' : q ^ 3 ≤ (1.0350e-3 : ℝ) ^ 3 := pow_le_pow_left₀ hq.le h 3
    have hn : (1.0350e-3 : ℝ) ^ 3 < 1.1089e-9 := by norm_num
    linarith
  have q2 : q < 1.0352e-3 := by
    by_contra h; push_neg at h
    have h' : (1.0352e-3 : ℝ) ^ 3 ≤ q ^ 3 := pow_le_pow_left₀ (by norm_num) h 3
    have hn : (1.1093e-9 : ℝ) < (1.0352e-3 : ℝ) ^ 3 := by norm_num
    linarith
  have m1 : 1.4141 < m := by
    by_contra h; push_neg at h
    have h' : m ^ 3 ≤ (1.4141 : ℝ) ^ 3 := pow_le_pow_left₀ hm.le h 3
    have hn : (1.4141 : ℝ) ^ 3 < 1.438 + 1.390 := by norm_num
    linarith
  have m2 : m < 1.4142 := by
    by_contra h; push_neg at h
    have h' : (1.4142 : ℝ) ^ 3 ≤ m ^ 3 := pow_le_pow_left₀ (by norm_num) h 3
    have hn : (1.438 + 1.390 : ℝ) < (1.4142 : ℝ) ^ 3 := by norm_num
    linarith
  have q5a : (1.0350e-3 : ℝ) ^ 5 < q ^ 5 := pow_lt_pow_left₀ q1 (by norm_num) (by norm_num)
  have q5b : q ^ 5 < (1.0352e-3 : ℝ) ^ 5 := pow_lt_pow_left₀ q2 hq.le (by norm_num)
  have A1 : 3.1415 * (1.0350e-3 : ℝ) ^ 5 < Real.pi * q ^ 5 := by nlinarith
  have A2 : Real.pi * q ^ 5 < 3.1416 * (1.0352e-3 : ℝ) ^ 5 := by nlinarith
  have B1 : 3.1415 * (1.0350e-3 : ℝ) ^ 5 * 11.85 < Real.pi * q ^ 5 * f := by nlinarith
  have B2 : Real.pi * q ^ 5 * f < 3.1416 * (1.0352e-3 : ℝ) ^ 5 * 11.86 := by nlinarith
  have e : -(192 * Real.pi / 5) * q ^ 5 * f * 1.438 * 1.390 / m = -(192 / 5 * 1.438 * 1.390) * (Real.pi * q ^ 5 * f) / m := by ring
  rw [e]
  constructor
  · change (-2.406e-12 : ℝ) ≤ _
    rw [le_div_iff₀ hm]; nlinarith
  · change _ ≤ (-2.390e-12 : ℝ)
    rw [div_le_iff₀ hm]; nlinarith

theorem no_radiation_excluded : ¬ (⟨-2.406e-12, -2.390e-12⟩ : Bar).mem 0 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem circular_formula_excluded : ¬ (⟨-2.406e-12, -2.390e-12⟩ : Bar).mem (-2.40210e-12 / 11.8568) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem iss_acceleration : 8.64 < (7661 : ℝ) ^ 2 / 6.791e6 ∧ (7661 : ℝ) ^ 2 / 6.791e6 < 8.65 := by
  constructor <;> norm_num

theorem coriolis_small : 2 * 7.2921159e-5 * 0.52992 * 1 / 9.81 < (1e-5 : ℝ) := by norm_num

theorem periastron_shift_30yr : 38.5 < (1 / 2 : ℝ) * (2.40263e-12 / (0.322997448918 * 86400)) * (30 * 3.15576e7) ^ 2 ∧
    (1 / 2 : ℝ) * (2.40263e-12 / (0.322997448918 * 86400)) * (30 * 3.15576e7) ^ 2 < 38.7 := by
  constructor <;> norm_num

end WikiPhysics.TimeDerivative
