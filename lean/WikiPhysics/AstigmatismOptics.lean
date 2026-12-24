import WikiPhysics.Basic

/-!
# Astigmatism of an off-axis spherical mirror (Coddington), and ophthalmic cylinder

* Axiom (our bar, a workshop tolerance, not a published measurement): the focal length of the
  mirror in the worked example is f = 1000 ± 1 mm. The angle of incidence is chosen so that
  cos θ = 0.98 exactly (θ ≈ 11.5°).
* Coddington (object at infinity): tangential focus f cos θ, sagittal focus f / cos θ.
  Propagated: astigmatic difference f(1/c − c) ∈ [40.36, 40.46] mm. This is propagation of
  our bar only.
* Exclusions: the two foci do not coincide (difference 0 excluded); the small-angle estimate
  f θ² ≈ 40.1 mm (with θ² ≈ 2(1 − c) = 0.04) lies outside the exact range — it is low by ~1 %.
* Algebra: the circle of least confusion sits at 2 f_t f_s/(f_t + f_s), and f_t f_s = f².
* Arithmetic: corneal radii 7.7 mm and 7.9 mm with keratometric index 1.3375 give
  43.83 D and 42.72 D, i.e. about 1.11 D of corneal astigmatism.
-/

namespace WikiPhysics.AstigmatismOptics

def mirrorF : Bar := ⟨1000 - 1, 1000 + 1⟩

axiom fMirror : ℝ
axiom fMirror_measured : mirrorF.mem fMirror

noncomputable def astigDiff (f c : ℝ) : ℝ := f / c - f * c

theorem astigDiff_within (f : ℝ) (hf : mirrorF.mem f) :
    (40.36 : ℝ) ≤ astigDiff f 0.98 ∧ astigDiff f 0.98 ≤ (40.46 : ℝ) := by
  obtain ⟨h1, h2⟩ := hf
  have h1' : (1000 - 1 : ℝ) ≤ f := h1
  have h2' : f ≤ (1000 + 1 : ℝ) := h2
  have e : astigDiff f 0.98 = f * (0.0396 / 0.98) := by unfold astigDiff; ring
  rw [e]
  constructor <;> nlinarith

theorem foci_distinct (f : ℝ) (hf : mirrorF.mem f) : astigDiff f 0.98 ≠ 0 := by
  intro h; have := (astigDiff_within f hf).1; rw [h] at this; norm_num at this

/-- Small-angle estimate f·2(1 − c) with f = 1000 gives 40, outside the exact range. -/
theorem small_angle_excluded (f : ℝ) (hf : mirrorF.mem f) :
    astigDiff f 0.98 ≠ 1000 * (2 * (1 - 0.98)) := by
  intro h; have := (astigDiff_within f hf).1; rw [h] at this; norm_num at this

theorem foci_product (f c : ℝ) (hc : c ≠ 0) : (f * c) * (f / c) = f ^ 2 := by
  rw [show (f * c) * (f / c) = f ^ 2 * (c / c) by ring, div_self hc, mul_one]

/-- Equal blur widths D(z − f_t)/f_t = D(f_s − z)/f_s at the harmonic mean. -/
theorem least_confusion (ft fs : ℝ) (ht : 0 < ft) (hs : 0 < fs) :
    (2 * ft * fs / (ft + fs) - ft) / ft = (fs - 2 * ft * fs / (ft + fs)) / fs := by
  have hsum : ft + fs ≠ 0 := by positivity
  have hz : 2 * ft * fs / (ft + fs) * (ft + fs) = 2 * ft * fs := div_mul_cancel₀ _ hsum
  rw [div_eq_div_iff ht.ne' hs.ne']
  linear_combination hz

theorem cornea_example :
    (43.83 : ℝ) < 0.3375 / 0.0077 ∧ 0.3375 / 0.0077 < (43.84 : ℝ) ∧
    (42.72 : ℝ) < 0.3375 / 0.0079 ∧ 0.3375 / 0.0079 < (42.73 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

end WikiPhysics.AstigmatismOptics
