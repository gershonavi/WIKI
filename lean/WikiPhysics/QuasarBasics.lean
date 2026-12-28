import WikiPhysics.Basic

/-!
# Quasar — קוואזר

* `lines_match`: the six lines measured by Schmidt (1963) agree with 1.158 × the laboratory wavelength to 7 Å (our tolerance).
* `eddington`: the balance of radiation pressure and gravity gives L = 4πGMm_p c/σ_T; `eddington_value`: between 1.25 and 1.26·10³¹ W per solar mass.
* `isco_efficiency`: E/(mc²) = (1 − 2x)/√(1 − 3x) at x = 1/6 has the square 8/9; `efficiency_value`: 5.7 %.
* `accretion`, `light_crossing`, `absolute_magnitude`, `growth_needed`.
* `apparent_speed_max`: β sin θ/(1 − β cos θ) ≤ βγ, written without square roots; `apparent_example`.

**Experimental axioms (published bars):** black hole mass (2.6 ± 1.1)·10⁸ suns and angular radius 46 ± 10 μas of 3C 273 (GRAVITY 2018, 90 %);
angular speed 0.76 ± 0.04 mas/yr (Pearson et al. 1981).
* `mass_within_error_bar`: f v² R/G with f = 4.7, v = 1400 km/s, R = 145 light days.
* `angle_within_error_bar`: 145 light days at 563 Mpc (H₀ = 70, Ω_m = 0.3, computed outside Lean).
* `superluminal`: the measured angular speed at 652 Mpc is more than 7 light years per year.
-/

namespace WikiPhysics.QuasarBasics

noncomputable section

/-- 10⁸ solar masses -/
axiom massBH : ℝ
axiom massBH_bar : (pm 2.6 1.1).mem massBH
/-- μas -/
axiom angBLR : ℝ
axiom angBLR_bar : (pm 46 10).mem angBLR
/-- mas per year -/
axiom angSpeed : ℝ
axiom angSpeed_bar : (pm 0.76 0.04).mem angSpeed

theorem lines_match : |(3239 : ℝ) - 1.158 * 2798| < 7 ∧ |(4595 : ℝ) - 1.158 * 3970| < 7 ∧ |(4753 : ℝ) - 1.158 * 4102| < 7 ∧
    |(5032 : ℝ) - 1.158 * 4340| < 7 ∧ |(5632 : ℝ) - 1.158 * 4861| < 7 ∧ |(5792 : ℝ) - 1.158 * 5007| < 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [abs_lt]; constructor <;> norm_num)

theorem eddington (L G M mp c s r : ℝ) (hr : r ≠ 0) (hc : c ≠ 0) (hs : s ≠ 0)
    (h : L / (4 * Real.pi * r ^ 2 * c) * s = G * M * mp / r ^ 2) : L = 4 * Real.pi * G * M * mp * c / s := by
  have hp := Real.pi_ne_zero
  field_simp at h ⊢
  linarith

/-- W per solar mass, in units of 10³¹ -/
theorem eddington_value : (1.25 : ℝ) < 4 * Real.pi * 6.6743e-11 * 1.98841e30 * 1.67262e-27 * 299792458 / 6.65246e-29 / 1e31 ∧
    4 * Real.pi * 6.6743e-11 * 1.98841e30 * 1.67262e-27 * 299792458 / 6.65246e-29 / 1e31 < 1.26 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by norm_num), lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num), div_lt_iff₀ (by norm_num)]; linarith

theorem isco_efficiency : ((1 : ℝ) - 2 * (1 / 6)) ^ 2 / (1 - 3 * (1 / 6)) = 8 / 9 := by norm_num

theorem efficiency_value : (0.9428 : ℝ) ^ 2 < 8 / 9 ∧ (8 / 9 : ℝ) < 0.9429 ^ 2 := by norm_num

/-- solar masses per year for 10⁴⁰ W at 10 % -/
theorem accretion : (17 : ℝ) < 1e40 / (0.1 * 299792458 ^ 2) * 3.156e7 / 1.98841e30 ∧ (1e40 : ℝ) / (0.1 * 299792458 ^ 2) * 3.156e7 / 1.98841e30 < 18 := by
  constructor <;> norm_num

theorem light_crossing : (173 : ℝ) < 299792458 * 86400 / 1.496e11 ∧ (299792458 : ℝ) * 86400 / 1.496e11 < 174 := by constructor <;> norm_num

/-- f v² R/(G M☉) in units of 10⁸ -/
def massPred : ℝ := 4.7 * (1.4e6) ^ 2 * (145 * 86400 * 299792458) / 6.6743e-11 / 1.98841e30 / 1e8

theorem mass_within_error_bar : (pm 2.6 1.1).mem massPred := by
  unfold massPred; dsimp only [Bar.mem, pm]; constructor <;> norm_num

theorem mass_value : (2.60 : ℝ) < massPred ∧ massPred < 2.61 := by unfold massPred; constructor <;> norm_num

theorem mass_difference : |massPred - massBH| < 1.12 := by
  obtain ⟨a, b⟩ := mass_value
  obtain ⟨c1, c2⟩ := massBH_bar
  dsimp only [pm] at c1 c2
  rw [abs_lt]; constructor <;> linarith

/-- μas: 145 light days at 563 Mpc -/
theorem angle_within_error_bar : (pm 46 10).mem (145 * 86400 * 299792458 / (563e6 * 3.0857e16) * 206264.8e6) := by
  dsimp only [Bar.mem, pm]; constructor <;> norm_num

/-- light years per year: 1 mas = 4.84814e-9 rad, 652 Mpc = 652·3.26156e6 light years -/
theorem superluminal : 7 < angSpeed * (4.84813e-9 * 652 * 3.26156e6) := by
  obtain ⟨a, b⟩ := angSpeed_bar
  dsimp only [pm] at a b
  have : (10.3 : ℝ) < 4.84813e-9 * 652 * 3.26156e6 := by norm_num
  nlinarith

/-- with C = cos θ, S = sin θ and g = γ: S β/(1 − βC) ≤ γβ, i.e. S² ≤ γ²(1 − βC)² -/
theorem apparent_speed_max (b C S g : ℝ) (hcs : C ^ 2 + S ^ 2 = 1) (hg : g ^ 2 * (1 - b ^ 2) = 1) : S ^ 2 ≤ g ^ 2 * (1 - b * C) ^ 2 := by
  have h : g ^ 2 * (1 - b * C) ^ 2 - S ^ 2 = (g * (C - b)) ^ 2 := by linear_combination (1 - C ^ 2) * hg - hcs
  nlinarith [sq_nonneg (g * (C - b))]

/-- sin 10° ≈ 0.17365, cos 10° ≈ 0.98481 -/
theorem apparent_example : (8.5 : ℝ) < 0.995 * 0.17365 / (1 - 0.995 * 0.98481) ∧ (0.995 : ℝ) * 0.17365 / (1 - 0.995 * 0.98481) < 8.7 := by
  constructor <;> norm_num

/-- growth times in Myr with τ = 50 Myr: e^15 < 3.6·10⁶ would need e > 2.7; stated with powers of e -/
theorem growth_needed : (3.6e6 : ℝ) < 2.7183 ^ 16 ∧ (2.7182 : ℝ) ^ 15 < 3.6e6 := by constructor <;> norm_num

end

end WikiPhysics.QuasarBasics
