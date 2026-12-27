import WikiPhysics.Basic

/-!
# Lens (עדשה (אופטיקה))

* **Measured value (axiom; the bar is ours).** The catalogue refractive index of the crown
  glass N-BK7 at the helium d line (587.56 nm), `n_d = 1.5168`. It is an axiom in the
  interval `1.5168 ± 0.0001`; the bar is **ours** (the catalogue quotes the value to the last
  digit, and we widen it by one unit).
* **Theory vs experiment.** The published three-term Sellmeier equation of N-BK7 gives
  `n_d ∈ (1.51679, 1.51681)` (`sellmeier_bk7_within_error_bar`). The Sellmeier formula is a
  fit to the same kind of data, so this is a consistency check, not an independent prediction.
* **Exact algebra.**
  - `thin_lens_from_surfaces`: adding the paraxial refraction equations of the two surfaces
    of a thin lens gives `1/s + 1/s' = (n − 1)(1/R₁ − 1/R₂)`.
  - `min_object_image_distance`: for a real image (`s > f > 0`) the object–image distance
    `s + s f/(s − f)` is at least `4f`, with equality at `s = 2f`.
  - `achromat_total_power`, `achromat_condition`: the thin achromatic doublet
    `f₁ = f (V₁ − V₂)/V₁`, `f₂ = −f (V₁ − V₂)/V₂` has total power `1/f` and satisfies
    `φ₁/V₁ + φ₂/V₂ = 0`.
* **Numbers.** The focal lengths of the worked examples (thin and thick biconvex lens,
  plano-convex lens and its back focal distance, ball lens), the image of the example
  object, the doublet focal lengths, the singlet focal shift `f/V`, the Airy radius, and the
  plate scale of a 50 mm lens (using `3.1415 < π < 3.1416`).
* **Not checked.** The paraxial single-surface formula itself (derived in the article), the
  thick-lens formula (used as given), the exact ray trace of the figure, and the Abbe number
  of F2 (taken from the catalogue).
-/

namespace WikiPhysics.OpticalLens
open WikiPhysics

noncomputable section

/-! ## N-BK7: Sellmeier equation vs catalogue value -/

/-- `n²` of N-BK7 as a function of `L = λ²` (μm²). -/
def nsqBK7 (L : ℝ) : ℝ :=
  1 + 1.03961212 * L / (L - 0.00600069867) + 0.231792344 * L / (L - 0.0200179144)
    + 1.01046945 * L / (L - 103.560653)

def nBK7 (lam : ℝ) : ℝ := Real.sqrt (nsqBK7 (lam ^ 2))

/-- Catalogue `n_d` of N-BK7. -/
axiom nd_meas : ℝ
/-- `1.5168 ± 0.0001` (our bar). -/
axiom nd_meas_bar : (pm 1.5168 0.0001).mem nd_meas

lemma nd_bounds : 1.51679 < nBK7 0.5875618 ∧ nBK7 0.5875618 < 1.51681 := by
  unfold nBK7
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; unfold nsqBK7; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; unfold nsqBK7; norm_num

theorem sellmeier_bk7_within_error_bar : (pm 1.5168 0.0001).mem (nBK7 0.5875618) := by
  obtain ⟨a, b⟩ := nd_bounds
  unfold pm Bar.mem; constructor <;> linarith

/-! ## Thin-lens equation -/

/-- First surface: `1/s + n/v = (n−1)/R₁`; second surface (object at the first image):
`−n/v + 1/s' = (1−n)/R₂`. Their sum is the thin-lens equation. -/
theorem thin_lens_from_surfaces (n s s' v R1 R2 : ℝ)
    (h1 : 1 / s + n / v = (n - 1) / R1) (h2 : -(n / v) + 1 / s' = (1 - n) / R2) :
    1 / s + 1 / s' = (n - 1) * (1 / R1 - 1 / R2) := by
  linear_combination h1 + h2

/-- Image distance from the thin-lens equation. -/
def img (f s : ℝ) : ℝ := s * f / (s - f)

theorem img_solves (f s : ℝ) (hf : f ≠ 0) (hs : s ≠ 0) (hsf : s - f ≠ 0) (hi : img f s ≠ 0) :
    1 / s + 1 / img f s = 1 / f := by
  unfold img at *
  have hsf' : s * f ≠ 0 := mul_ne_zero hs hf
  field_simp
  ring

theorem example_image : img 100 300 = 150 ∧ -(img 100 300) / 300 = -0.5 := by
  unfold img; constructor <;> norm_num

theorem min_object_image_distance (f s : ℝ) (hf : 0 < f) (hs : f < s) :
    4 * f ≤ s + img f s := by
  have hpos : 0 < s - f := sub_pos.mpr hs
  have key : s + img f s - 4 * f = (s - 2 * f) ^ 2 / (s - f) := by
    unfold img; field_simp; ring
  have : 0 ≤ (s - 2 * f) ^ 2 / (s - f) := by positivity
  linarith

theorem min_attained (f : ℝ) (hf : 0 < f) : 2 * f + img f (2 * f) = 4 * f := by
  unfold img
  have : 2 * f - f = f := by ring
  rw [this]; field_simp; ring

/-! ## Lensmaker numbers (n = 1.5168, lengths in mm) -/

theorem biconvex_thin :
    (96.7 : ℝ) < 1 / ((1.5168 - 1) * (1 / 100 - 1 / (-100))) ∧
      1 / ((1.5168 - 1) * (1 / 100 - 1 / (-100))) < (96.8 : ℝ) := by
  constructor <;> norm_num

/-- Thick lens, centre thickness 10 mm. -/
theorem biconvex_thick :
    (98.4 : ℝ) < 1 / ((1.5168 - 1) * (1 / 100 - 1 / (-100) + (1.5168 - 1) * 10 / (1.5168 * 100 * (-100)))) ∧
      1 / ((1.5168 - 1) * (1 / 100 - 1 / (-100) + (1.5168 - 1) * 10 / (1.5168 * 100 * (-100)))) < (98.5 : ℝ) := by
  constructor <;> norm_num

/-- Plano-convex lens of the figure: R = 40 mm, d = 10 mm. -/
theorem planoconvex :
    77.3 < (40 : ℝ) / (1.5168 - 1) ∧ (40 : ℝ) / (1.5168 - 1) < 77.5 ∧
      70.8 < (40 : ℝ) / (1.5168 - 1) - 10 / 1.5168 ∧ (40 : ℝ) / (1.5168 - 1) - 10 / 1.5168 < 70.9 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Ball lens, diameter 10 mm: effective focal length n D / (4 (n − 1)). -/
theorem ball_lens : 7.33 < (1.5168 : ℝ) * 10 / (4 * (1.5168 - 1)) ∧
    (1.5168 : ℝ) * 10 / (4 * (1.5168 - 1)) < 7.34 := by
  constructor <;> norm_num

/-! ## Achromatic doublet -/

theorem achromat_total_power (f V1 V2 : ℝ) (hf : f ≠ 0) (h1 : V1 ≠ 0) (h2 : V2 ≠ 0)
    (h12 : V1 - V2 ≠ 0) :
    1 / (f * (V1 - V2) / V1) + 1 / (-(f * (V1 - V2)) / V2) = 1 / f := by
  field_simp
  ring

theorem achromat_condition (f V1 V2 : ℝ) (hf : f ≠ 0) (h1 : V1 ≠ 0) (h2 : V2 ≠ 0)
    (h12 : V1 - V2 ≠ 0) :
    1 / (f * (V1 - V2) / V1) / V1 + 1 / (-(f * (V1 - V2)) / V2) / V2 = 0 := by
  field_simp
  ring

theorem doublet_numbers :
    43.32 < (100 : ℝ) * (64.17 - 36.37) / 64.17 ∧ (100 : ℝ) * (64.17 - 36.37) / 64.17 < 43.33 ∧
      76.43 < (100 : ℝ) * (64.17 - 36.37) / 36.37 ∧ (100 : ℝ) * (64.17 - 36.37) / 36.37 < 76.44 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Longitudinal chromatic aberration of a singlet: f_C − f_F ≈ f/V. -/
theorem singlet_shift : 1.55 < (100 : ℝ) / 64.17 ∧ (100 : ℝ) / 64.17 < 1.56 := by
  constructor <;> norm_num

/-! ## Diffraction and plate scale -/

/-- Airy radius 1.22 λ N for λ = 550 nm, N = 4, in μm. -/
theorem airy_radius : (1.22 : ℝ) * 0.55 * 4 = 2.684 := by norm_num

/-- One degree on the sensor of a 50 mm lens, in mm: 50 π/180. -/
theorem plate_scale : 0.872 < 50 * Real.pi / 180 ∧ 50 * Real.pi / 180 < 0.873 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor <;> linarith

end

end WikiPhysics.OpticalLens
