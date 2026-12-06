import WikiPhysics.Basic

/-!
# Virtual image — apparent depth and the refractive index of water

* Experimental axiom: n(water) from the depth of the virtual image, 1.327 ± 0.004 (Pal, Sarkar &
  Chakrabarti, arXiv:2111.06735); the wavelength is not stated, so we use the 2σ bar ±0.008.
* Theory: d' = d/n with the IAPWS refractive index at 30 °C: 1.3305 (656 nm), 1.3323 (589 nm) — inside.
* Excluded: no refraction (n = 1) and an image below the object (d' = n d, inferred 0.750).
* Worked identities: diverging lens, magnifier, convex mirror, mirror height.
-/

namespace WikiPhysics.VirtualImage

axiom nWater : ℝ
axiom nWater_measured : (pm 1.327 0.008).mem nWater

theorem iapws_within_error_bar : (pm 1.327 0.008).mem 1.3305 ∧ (pm 1.327 0.008).mem 1.3323 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num

theorem no_refraction_excluded : ¬ (pm 1.327 0.008).mem 1 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem image_below_excluded : ¬ (pm 1.327 0.008).mem (1 / 1.333) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Thin lens 1/s + 1/s' = 1/f: f = −20, s = 30 → s' = −12, m = 0.4. -/
theorem diverging_lens : (1 : ℝ) / 30 + 1 / (-12) = 1 / (-20) ∧ (12 : ℝ) / 30 = 0.4 := by
  constructor <;> norm_num

/-- Magnifier f = 5 cm with the image at −25 cm: s = 25/6 cm, magnification 6 = 1 + 25/5. -/
theorem magnifier : (1 : ℝ) / (25 / 6) + 1 / (-25) = 1 / 5 ∧ (25 : ℝ) / (25 / 6) = 1 + 25 / 5 := by
  constructor <;> norm_num

/-- Convex mirror f = −0.8 m, s = 10 m: s' = −1/1.35, m = 1/13.5. -/
theorem convex_mirror : (1 : ℝ) / 10 + 1 / (-(1 / 1.35)) = 1 / (-0.8) ∧ (1 / 1.35 : ℝ) / 10 = 1 / 13.5 := by
  constructor <;> norm_num

/-- Mirror height for any person: (H − e/2) − (H − e)/2 = H/2. -/
theorem half_height (H e : ℝ) : (H - e / 2) - (H - e) / 2 = H / 2 := by ring

theorem apparent_depth : (1.500 : ℝ) < 2 / 1.333 ∧ (2 : ℝ) / 1.333 < 1.501 := by
  constructor <;> norm_num

end WikiPhysics.VirtualImage
