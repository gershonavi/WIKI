import WikiPhysics.Basic

/-!
# Australasian strewnfield — the age of the impact and the speed of the ejecta

* Experimental axiom: ⁴⁰Ar/³⁹Ar age of the Australasian tektites, 788.1 ± 2.8 thousand years
  (Jourdan, Nomade, Wingate, Eroglu & Deino 2019, Meteoritics & Planetary Science 54, 2573;
  four tektites from Thailand, China, Vietnam and Australia).
* Within: the rounded value "about 788 000 years" used in the article (the same measurement).
* Excluded: the Brunhes–Matuyama geomagnetic reversal (773 ka, recent ⁴⁰Ar/³⁹Ar-calibrated age;
  781 ka, the older astronomically tuned value quoted in the article) — the impact is not
  contemporaneous with the reversal — and the Ivory Coast tektites (≈ 1070 ka).
* Calculation (ballistic flight over a spherical Earth, no air): to reach a range angle Φ with
  s = sin(Φ/2), the minimum launch speed satisfies v² = g R · 2s/(1 + s). For 9000 km
  (s between 0.649 and 0.650) 2s/(1+s) lies between 0.787 and 0.788.
-/

namespace WikiPhysics.AustralasianStrewnfield

/-- Age in thousands of years. -/
axiom ageKa : ℝ
axiom jourdan2019 : (pm 788.1 2.8).mem ageKa

theorem rounded_788_within_error_bar : (pm 788.1 2.8).mem (788 : ℝ) := by
  constructor <;> norm_num

theorem brunhes_matuyama_773_excluded : ¬ (pm 788.1 2.8).mem (773 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

theorem brunhes_matuyama_781_excluded : ¬ (pm 788.1 2.8).mem (781 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

theorem ivory_coast_excluded : ¬ (pm 788.1 2.8).mem (1070 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

/-- The impact preceded the 773 ka reversal by at least 12 thousand years. -/
theorem impact_precedes_reversal : 773 + 12 < ageKa := by
  obtain ⟨h, _⟩ := jourdan2019
  change (788.1 : ℝ) - 2.8 ≤ ageKa at h
  linarith

theorem launch_factor_window (s : ℝ) (h1 : 0.649 < s) (h2 : s < 0.650) :
    0.787 < 2 * s / (1 + s) ∧ 2 * s / (1 + s) < 0.788 := by
  have hp : 0 < 1 + s := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; linarith

end WikiPhysics.AustralasianStrewnfield
