import WikiPhysics.Basic

/-!
# Autocollimator — what "100 times better than one arcsecond" asks of the detector

An electronic autocollimator resolving 0.01″ with an objective of focal length f must locate
the returning image to 2 · 0.01″ · f.

* Axiom: objective focal length f = 300 mm, with *our* bar ± 0.5 mm.
* **Propagation only**:
  - `centroid_shift`: for every f in the bar, a 0.01″ tilt moves the image by 29.0–29.2 nm,
    i.e. well under a hundredth of a 5 µm detector pixel (`below_pixel_hundredth`);
  - `diffraction_spot`: the Airy angular radius 1.22 λ/D for λ = 633 nm and D = 50 mm,
    15.4 µrad, is more than 300 times the 0.01″ step — so the resolution comes from
    centroiding a spot, not from resolving it.
-/

namespace WikiPhysics.Autocollimator

noncomputable def arcsec : ℝ := Real.pi / 648000

def fBar : Bar := ⟨299.5, 300.5⟩
axiom fObj : ℝ
axiom fObj_measured : fBar.mem fObj

/-- Image shift in nm for a tilt of 0.01″ and focal length f in mm. -/
noncomputable def shiftNm (f : ℝ) : ℝ := 2 * (0.01 * arcsec) * f * 1e6

theorem centroid_shift (f : ℝ) (hf : fBar.mem f) : 29.0 < shiftNm f ∧ shiftNm f < 29.2 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  obtain ⟨h1, h2⟩ := hf
  norm_num [fBar] at h1 h2
  unfold shiftNm arcsec
  constructor <;> nlinarith

theorem below_pixel_hundredth (f : ℝ) (hf : fBar.mem f) : shiftNm f < 5000 / 100 := by
  have := (centroid_shift f hf).2
  linarith

theorem diffraction_spot : 300 * (0.01 * arcsec) < 1.22 * 633e-9 / 0.05 := by
  have p2 := Real.pi_lt_d6
  unfold arcsec
  nlinarith

end WikiPhysics.Autocollimator
