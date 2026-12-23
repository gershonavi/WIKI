import WikiPhysics.Basic

/-!
# Activation product — cobalt-60 and neutron activation

* Experimental axiom: the half-life of ⁶⁰Co, T½ = 1925.23 ± 0.27 d
  (IAEA CRP "Update of X-ray and gamma-ray decay data standards", STI/PUB/1287, 2007).
* Within: the commonly quoted 5.2714 a (Julian years of 365.25 d) is 1925.38 d, inside the bar.
* Excluded: a rounded "5.3 years" (1935.8 d) and "5.2 years" (1899.3 d) both lie outside the bar.
* Propagated bar: the specific activity λ·N of 1 g of ⁶⁰Co, with λ = ln 2 / T½ and
  N = N_A / 59.9338, lies in [4.186·10¹³, 4.188·10¹³] Bq for every T½ in the bar
  (about 1131 Ci). This is arithmetic propagated from the axiom, not an independent test.
* Calculations: saturation activity of 1 g of gold in a thermal flux of 10¹² n cm⁻² s⁻¹
  (σ = 98.65 b) ≈ 3.016·10¹¹ Bq; ten half-lives of ¹⁶N (7.13 s) leave 1/1024.
* Consistency note: the value (0.01 ± 0.03)·10⁵ a for ³⁶Cl printed in the English article is
  disjoint from the LNHB value (3.01 ± 0.02)·10⁵ a; the latter is used in the Hebrew article.
-/

namespace WikiPhysics.ActivationProduct

/-- ⁶⁰Co half-life in days, IAEA 2007. -/
def co60Bar : Bar := ⟨1925.23 - 0.27, 1925.23 + 0.27⟩

axiom co60HalfLife : ℝ
axiom co60_measured : co60Bar.mem co60HalfLife

theorem julian_within_error_bar : co60Bar.mem (5.2714 * 365.25) := by
  show (1925.23 - 0.27 : ℝ) ≤ 5.2714 * 365.25 ∧ (5.2714 * 365.25 : ℝ) ≤ 1925.23 + 0.27
  norm_num

theorem five_point_three_excluded : ¬ co60Bar.mem (5.3 * 365.25) := by
  rintro ⟨_, h⟩
  have h' : (5.3 * 365.25 : ℝ) ≤ 1925.23 + 0.27 := h
  norm_num at h'

theorem five_point_two_excluded : ¬ co60Bar.mem (5.2 * 365.25) := by
  rintro ⟨h, _⟩
  have h' : (1925.23 - 0.27 : ℝ) ≤ 5.2 * 365.25 := h
  norm_num at h'

/-- Specific activity (Bq per gram) for a half-life `T` in days. -/
noncomputable def specificActivity (T : ℝ) : ℝ :=
  Real.log 2 * ((1 / 59.9338 : ℝ) * 6.02214076e23) / (T * 86400)

theorem specific_activity_bar (T : ℝ) (hT : co60Bar.mem T) :
    (4.186e13 : ℝ) ≤ specificActivity T ∧ specificActivity T ≤ 4.188e13 := by
  obtain ⟨h1, h2⟩ := hT
  have h1' : (1925.23 - 0.27 : ℝ) ≤ T := h1
  have h2' : T ≤ (1925.23 + 0.27 : ℝ) := h2
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have hpos : (0 : ℝ) < T * 86400 := by nlinarith
  unfold specificActivity
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith

theorem measured_specific_activity :
    (4.186e13 : ℝ) ≤ specificActivity co60HalfLife ∧
    specificActivity co60HalfLife ≤ 4.188e13 :=
  specific_activity_bar _ co60_measured

theorem curies : (1131 : ℝ) ≤ 4.186e13 / 3.7e10 ∧ (4.188e13 : ℝ) / 3.7e10 ≤ 1132 := by
  constructor <;> norm_num

theorem gold_saturation :
    (3.01e11 : ℝ) ≤ (1 / 196.966570 * 6.02214076e23) * 98.65e-24 * 1e12 ∧
    (1 / 196.966570 * 6.02214076e23 : ℝ) * 98.65e-24 * 1e12 ≤ 3.02e11 := by
  constructor <;> norm_num

theorem n16_ten_half_lives : ((1 : ℝ) / 2) ^ 10 = 1 / 1024 := by norm_num

theorem cl36_values_disjoint : (0.01e5 + 0.03e5 : ℝ) < 3.01e5 - 0.02e5 := by norm_num

end WikiPhysics.ActivationProduct
