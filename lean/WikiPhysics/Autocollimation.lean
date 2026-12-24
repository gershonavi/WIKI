import WikiPhysics.Basic

/-!
# Autocollimation — image displacement d = 2θf

A mirror tilted by θ turns the reflected collimated beam by 2θ, so the returning image is
displaced in the focal plane by d = 2θf.

* Axiom: the focal length of a typical autocollimator objective, f = 300 mm, with *our*
  bar ± 0.5 mm (a measured value of the order a maker quotes).
* **Propagation only** — there is no independent measurement of d here:
  - `arcsec_bounds`: one arcsecond is π/648 000 rad, between 4.848 and 4.849 µrad;
  - `displacement_one_arcsec`: for every f in the bar, a 1″ tilt moves the image by
    2.90–2.92 µm;
  - `factor_two_matters`: the single-angle formula θf would give less than 1.46 µm, so the two
    predictions differ by more than the width of the bar.
-/

namespace WikiPhysics.Autocollimation

noncomputable def arcsec : ℝ := Real.pi / 648000

def fBar : Bar := ⟨299.5, 300.5⟩
axiom fObj : ℝ
axiom fObj_measured : fBar.mem fObj

theorem arcsec_bounds : 4.848e-6 < arcsec ∧ arcsec < 4.849e-6 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  unfold arcsec
  constructor <;> linarith

/-- Image displacement in µm for tilt θ (rad) and focal length f (mm). -/
noncomputable def disp (θ f : ℝ) : ℝ := 2 * θ * f * 1000

theorem displacement_one_arcsec (f : ℝ) (hf : fBar.mem f) :
    2.90 < disp arcsec f ∧ disp arcsec f < 2.92 := by
  obtain ⟨a1, a2⟩ := arcsec_bounds
  obtain ⟨h1, h2⟩ := hf
  norm_num [fBar] at h1 h2
  unfold disp
  constructor <;> nlinarith

theorem factor_two_matters (f : ℝ) (hf : fBar.mem f) : arcsec * f * 1000 < 1.46 := by
  obtain ⟨-, a2⟩ := arcsec_bounds
  obtain ⟨h1, h2⟩ := hf
  norm_num [fBar] at h1 h2
  have ha : 0 < arcsec := by unfold arcsec; positivity
  nlinarith

end WikiPhysics.Autocollimation
