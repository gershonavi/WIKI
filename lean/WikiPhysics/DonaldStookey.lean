import WikiPhysics.Basic

/-!
# S. Donald Stookey — glass-ceramics

* Bar: the tightest thermal-expansion class of commercial zero-expansion glass-ceramics,
  0 ± 0.02 × 10⁻⁶ K⁻¹ (0–50 °C). This is a manufacturing tolerance class, not a single measurement;
  the article says so.
* Theory: rule of mixtures α = f α_c + (1 − f) α_g with a negative-expansion crystal phase.
  For any α_c < 0 < α_g the fraction f* = α_g/(α_g − α_c) gives α = 0 — inside the class.
* Excluded: the untreated glass (α_g, here 3.0 × 10⁻⁶ K⁻¹) and a 1 % error in f with the illustrative values.
* Worked numbers: classical nucleation r* = 2γ/ΔG_v, ΔG* = 16πγ³/(3ΔG_v²) and its k_BT ratio,
  and the thermal-stress comparison with ordinary glass.
-/

namespace WikiPhysics.DonaldStookey

/-- Expansion coefficient in units of 10⁻⁶ K⁻¹. -/
axiom alpha_class0 : ℝ
axiom alpha_class0_spec : (pm 0 0.02).mem alpha_class0

noncomputable def mix (f ac ag : ℝ) : ℝ := f * ac + (1 - f) * ag

theorem mix_zero (ac ag : ℝ) (hac : ac < 0) (hag : 0 < ag) :
    mix (ag / (ag - ac)) ac ag = 0 := by
  have h : ag - ac ≠ 0 := by linarith
  unfold mix; field_simp; ring

theorem rule_of_mixtures_within_error_bar (ac ag : ℝ) (hac : ac < 0) (hag : 0 < ag) :
    (pm 0 0.02).mem (mix (ag / (ag - ac)) ac ag) := by
  rw [mix_zero ac ag hac hag]; constructor <;> norm_num

theorem glass_excluded : ¬ (pm 0 0.02).mem 3.0 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- With α_g = 3.0, α_c = −0.6, a 1 % error in f moves α by 0.036 — outside class 0. -/
theorem one_percent_excluded : ¬ (pm 0 0.02).mem (mix (3.0 / 3.6 + 0.01) (-0.6) 3.0) := by
  unfold mix; rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Critical radius 2γ/ΔG_v = 2·0.1/(4×10⁸) = 0.5 nm. -/
theorem critical_radius : 2 * (0.1 : ℝ) / 4e8 = 5e-10 := by norm_num

/-- Barrier ΔG* = 16πγ³/(3ΔG_v²) in units of k_BT at 900 K: between 8.4 and 8.5. -/
theorem barrier :
    (8.4 : ℝ) < 16 * Real.pi * 0.1 ^ 3 / (3 * (4e8) ^ 2) / (1.380649e-23 * 900) ∧
    16 * Real.pi * 0.1 ^ 3 / (3 * (4e8) ^ 2) / (1.380649e-23 * 900) < (8.5 : ℝ) := by
  have p1 := Real.pi_gt_d6; have p2 := Real.pi_lt_d6
  constructor
  · rw [lt_div_iff₀ (by norm_num), lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num), div_lt_iff₀ (by norm_num)]; nlinarith

/-- Halving ΔG_v multiplies the barrier by exactly 4. -/
theorem barrier_scaling (g d : ℝ) (hd : d ≠ 0) :
    16 * Real.pi * g ^ 3 / (3 * (d / 2) ^ 2) = 4 * (16 * Real.pi * g ^ 3 / (3 * d ^ 2)) := by
  field_simp; ring

/-- Thermal stress per kelvin, E α/(1 − ν): 72e9 · 1e-7/0.78 ≈ 9.2 kPa; 40 MPa needs more than 4000 K. -/
theorem shock : (4000 : ℝ) < 40e6 / (72e9 * 1e-7 / 0.78) := by
  rw [lt_div_iff₀ (by norm_num)]; norm_num

end WikiPhysics.DonaldStookey
