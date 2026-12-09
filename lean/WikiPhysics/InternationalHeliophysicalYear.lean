import WikiPhysics.Basic

/-!
# International Heliophysical Year — solar wind meets the magnetosphere

* Observational bar: the typical subsolar magnetopause standoff, 10–12 Earth radii (average 11.0 R_E in
  Fairfield's 1971 synthesis of IMP crossings). This is a typical observed range, not one measurement's error bar;
  the article says so.
* Theory: Chapman–Ferraro pressure balance with the boundary field doubled,
  (r/R_E)⁶ = 2B₀²/(μ₀ k n m_p v²), for B₀ = 3.0 × 10⁻⁵ T, k = 0.88, n = 5 cm⁻³, v = 400 km/s → 10.3 R_E — inside.
* Excluded: the same balance without the field doubling (8.2 R_E).
* Worked numbers: Parker spiral tan ψ = Ωr/v ≈ 1.07, the 4.3-day travel time.
-/

namespace WikiPhysics.InternationalHeliophysicalYear

axiom r0 : ℝ
axiom r0_observed : (Bar.mk 10 12).mem r0

/-- (r/R_E)⁶ for the doubled field: 2B₀²/(μ₀ k ρ v²), μ₀ = 4π × 10⁻⁷. -/
noncomputable def ratio6 (f : ℝ) : ℝ :=
  (f ^ 2 / 2) * (3.0e-5) ^ 2 / (4 * Real.pi * 1e-7) / (0.88 * 5e6 * 1.67262192e-27 * (4e5) ^ 2)

theorem doubled_bounds : (10 : ℝ) ^ 6 < ratio6 2 ∧ ratio6 2 < (12 : ℝ) ^ 6 := by
  have p1 := Real.pi_gt_d6; have p2 := Real.pi_lt_d6
  unfold ratio6
  have hd : 0 < 4 * Real.pi * 1e-7 := by positivity
  constructor
  · rw [lt_div_iff₀ (by norm_num), lt_div_iff₀ hd]; nlinarith
  · rw [div_lt_iff₀ (by norm_num), div_lt_iff₀ hd]; nlinarith

/-- x⁶ monotone on positives: if 10⁶ < r⁶ < 12⁶ and r > 0 then 10 < r < 12. -/
theorem sixth_root (r : ℝ) (hr : 0 < r) (h1 : (10 : ℝ) ^ 6 < r ^ 6) (h2 : r ^ 6 < (12 : ℝ) ^ 6) :
    (Bar.mk 10 12).mem r := by
  constructor
  · change (10:ℝ) ≤ r
    by_contra h; push_neg at h
    have := pow_lt_pow_left₀ h hr.le (by norm_num : (6:ℕ) ≠ 0); linarith
  · change r ≤ (12:ℝ)
    by_contra h; push_neg at h
    have := pow_lt_pow_left₀ h (by norm_num) (by norm_num : (6:ℕ) ≠ 0); linarith

/-- The standoff r with r⁶ = ratio6 2 lies in the observed range. -/
theorem chapman_ferraro_within_error_bar (r : ℝ) (hr : 0 < r) (h : r ^ 6 = ratio6 2) :
    (Bar.mk 10 12).mem r := by
  obtain ⟨a, b⟩ := doubled_bounds
  exact sixth_root r hr (h ▸ a) (h ▸ b)

/-- Without doubling, (r/R_E)⁶ is a quarter of the above, below 9⁶; so r < 9 and it is excluded. -/
theorem no_doubling_excluded (r : ℝ) (hr : 0 < r) (h : r ^ 6 = ratio6 1) : ¬ (Bar.mk 10 12).mem r := by
  have p1 := Real.pi_gt_d6
  have hb : ratio6 1 < (9 : ℝ) ^ 6 := by
    unfold ratio6
    have hd : 0 < 4 * Real.pi * 1e-7 := by positivity
    rw [div_lt_iff₀ (by norm_num), div_lt_iff₀ hd]; nlinarith
  rintro ⟨h1, _⟩; change (10:ℝ) ≤ r at h1
  have : (10:ℝ) ^ 6 ≤ r ^ 6 := pow_le_pow_left₀ (by norm_num) h1 6
  linarith

/-- Parker spiral: Ω r / v at 1 AU and 400 km/s. -/
theorem parker : (1.07 : ℝ) < 2.865e-6 * 1.496e11 / 4e5 ∧ (2.865e-6 * 1.496e11 / 4e5 : ℝ) < 1.072 := by
  constructor <;> norm_num

theorem travel_days : (4.32 : ℝ) < 1.496e11 / 4e5 / 86400 ∧ (1.496e11 / 4e5 / 86400 : ℝ) < 4.33 := by
  constructor <;> norm_num

end WikiPhysics.InternationalHeliophysicalYear
