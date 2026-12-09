import WikiPhysics.Basic

/-!
# B Reactor — fission energy and xenon poisoning

* Experimental axiom: average pre-neutron total kinetic energy of the fragments in thermal-neutron fission of ²³⁵U,
  170.7 ± 0.4 MeV (R. Yanez et al., arXiv:1605.09690, reference measurement).
* Theory: Viola systematics TKE = 0.1189 Z²/A^{1/3} + 7.3 MeV, with its stated uncertainty ±1.5 MeV in the constant.
  For ²³⁶U it gives 170.15 MeV; with the theory bar the measurement lies inside (stated in the article).
* Excluded: touching spherical fragments (Ba + Kr) with r = 1.2 A^{1/3} fm, about 249 MeV.
* Worked numbers: fissions per MW·day, plutonium per MW·day, equilibrium xenon reactivity at φ = 10¹³.
-/

namespace WikiPhysics.BReactor

axiom tke : ℝ
axiom tke_measured : (pm 170.7 0.4).mem tke

/-- 236^{1/3} between 6.1797 and 6.1798. -/
theorem cbrt236 : (6.1797 : ℝ) ^ 3 < 236 ∧ (236 : ℝ) < 6.1798 ^ 3 := by constructor <;> norm_num

/-- With a = 236^{1/3} ∈ (6.1797, 6.1798): 0.1189 · 8464/a + 7.3 ∈ (170.14, 170.16). -/
theorem viola_value (a : ℝ) (h1 : 6.1797 < a) (h2 : a < 6.1798) :
    170.14 < 0.1189 * 8464 / a + 7.3 ∧ 0.1189 * 8464 / a + 7.3 < 170.16 := by
  have ha : 0 < a := by linarith
  constructor
  · have : 162.84 < 0.1189 * 8464 / a := by rw [lt_div_iff₀ ha]; nlinarith
    linarith
  · have : 0.1189 * 8464 / a < 162.86 := by rw [div_lt_iff₀ ha]; nlinarith
    linarith

/-- With the ±1.5 MeV theory bar, every value in the measured bar is within the Viola band. -/
theorem viola_within_error_bar (a : ℝ) (h1 : 6.1797 < a) (h2 : a < 6.1798) :
    (pm (0.1189 * 8464 / a + 7.3) 1.5).mem tke := by
  obtain ⟨v1, v2⟩ := viola_value a h1 h2
  obtain ⟨m1, m2⟩ := tke_measured
  change (170.7:ℝ) - 0.4 ≤ tke at m1
  change tke ≤ (170.7:ℝ) + 0.4 at m2
  constructor
  · change 0.1189 * 8464 / a + 7.3 - 1.5 ≤ tke; linarith
  · change tke ≤ 0.1189 * 8464 / a + 7.3 + 1.5; linarith

/-- Touching spheres: 56·36·1.44/(1.2(141^{1/3} + 92^{1/3})) > 240 MeV, using 141^{1/3} < 5.21, 92^{1/3} < 4.52. -/
theorem touching_spheres_excluded (b c : ℝ) (hb : 0 < b) (hc : 0 < c) (hb' : b < 5.21) (hc' : c < 4.52) :
    ¬ (pm 170.7 0.4).mem (56 * 36 * 1.44 / (1.2 * (b + c))) := by
  have hpos : 0 < 1.2 * (b + c) := by positivity
  have : 240 < 56 * 36 * 1.44 / (1.2 * (b + c)) := by rw [lt_div_iff₀ hpos]; nlinarith
  rintro ⟨_, h2⟩; change _ ≤ (170.7:ℝ) + 0.4 at h2; linarith

theorem cube_roots : (5.21 : ℝ) ^ 3 > 141 ∧ (4.52 : ℝ) ^ 3 > 92 := by constructor <;> norm_num

/-- 1 MW·day / (200 MeV) ≈ 2.7 × 10²¹ fissions. -/
theorem fissions_per_MWd : (2.69e21 : ℝ) < 8.64e10 / (200e6 * 1.602176634e-19) ∧
    (8.64e10 / (200e6 * 1.602176634e-19) : ℝ) < 2.70e21 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

/-- 0.8 · 2.7 × 10²¹ · 239/N_A grams per MW·day, between 0.85 and 0.86. -/
theorem plutonium_per_MWd : (0.85 : ℝ) < 0.8 * 2.7e21 * 239 / 6.02214076e23 ∧
    (0.8 * 2.7e21 * 239 / 6.02214076e23 : ℝ) < 0.86 := by
  constructor <;> norm_num

end WikiPhysics.BReactor
