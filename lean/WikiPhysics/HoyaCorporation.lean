import WikiPhysics.Basic

/-!
# Hoya Corporation — myopia-control lenses, EUV mask blanks, glass platters

* Experimental axiom: in the 2-year randomised trial of Hoya's DIMS spectacle lens
  (Lam et al., Br. J. Ophthalmol. 104, 363 (2020)), the mean axial elongation of the eyes in the
  DIMS group was 0.21 ± 0.02 mm (standard error).
* Within (honest note: an arithmetic consistency check, not an independent prediction): the
  control group's 0.55 mm reduced by the paper's stated 62 % gives 0.209 mm.
* Excluded: the control-group value (0.55 mm), no growth at all (0), and the "pure axial"
  prediction of a schematic eye from the DIMS refraction change, 0.41 D / 2.69 D per mm =
  0.152 mm — in growing children the lens loses power and part of the eye's growth is hidden.
* Calculations: schematic-eye length n′/P and sensitivity P²/n′; where the +3.50 D DIMS
  segments focus; edge thickness of a −6 D lens in n = 1.5 and n = 1.74; first-order Bragg
  period of an EUV Mo/Si mirror at 6°; hoop stress in a spinning 2.5-inch glass platter.
-/

namespace WikiPhysics.HoyaCorporation

axiom axialDIMS : ℝ
axiom lam2020_axial : (pm 0.21 0.02).mem axialDIMS

theorem reduction_within_error_bar : (pm 0.21 0.02).mem ((0.55 : ℝ) * (1 - 0.62)) := by
  unfold pm Bar.mem; constructor <;> norm_num

theorem control_excluded : ¬ (pm 0.21 0.02).mem (0.55 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem no_growth_excluded : ¬ (pm 0.21 0.02).mem (0 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem schematic_eye_excluded : ¬ (pm 0.21 0.02).mem ((0.41 : ℝ) / 2.69) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

/-- Schematic eye: P = 60 D, n′ = 1.336. Length (mm) and dP/dL (D per mm). -/
theorem schematic_eye :
    (22.26 : ℝ) < 1.336 / 60 * 1000 ∧ (1.336 : ℝ) / 60 * 1000 < 22.27 ∧
      (2.69 : ℝ) < 60 ^ 2 / 1.336 / 1000 ∧ (60 : ℝ) ^ 2 / 1.336 / 1000 < 2.70 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- +3.50 D segments: focus at n′/(P + 3.5), i.e. about 1.23 mm in front of the retina. -/
theorem dims_focus :
    (1.22 : ℝ) < 1.336 / 60 * 1000 - 1.336 / 63.5 * 1000 ∧
      (1.336 : ℝ) / 60 * 1000 - 1.336 / 63.5 * 1000 < 1.24 := by
  constructor <;> norm_num

/-- Edge thickening h² F / (2 (n − 1)) of a −6 D lens, h = 30 mm. -/
theorem lens_edge :
    (0.03 : ℝ) ^ 2 * 6 / (2 * (1.5 - 1)) = 0.0054 ∧
      (0.00364 : ℝ) < 0.03 ^ 2 * 6 / (2 * (1.74 - 1)) ∧ (0.03 : ℝ) ^ 2 * 6 / (2 * (1.74 - 1)) < 0.00365 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Bragg period d = λ / (2 cos θ), λ = 13.5 nm, cos 6° ≈ 0.99452. -/
theorem euv_period :
    (6.78 : ℝ) < 13.5 / (2 * 0.99452) ∧ (13.5 : ℝ) / (2 * 0.99452) < 6.79 := by
  constructor <;> norm_num

/-- Hoop stress (3 + ν)/8 · ρ ω² r², ν = 0.22, ρ = 2500, ω = 753.98 rad/s, r = 32.5 mm (Pa). -/
theorem platter_stress :
    (600e3 : ℝ) < (3 + 0.22) / 8 * 2500 * 753.98 ^ 2 * 0.0325 ^ 2 ∧
      (3 + 0.22 : ℝ) / 8 * 2500 * 753.98 ^ 2 * 0.0325 ^ 2 < 610e3 := by
  constructor <;> norm_num

end WikiPhysics.HoyaCorporation
