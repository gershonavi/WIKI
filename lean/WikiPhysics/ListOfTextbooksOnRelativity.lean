import WikiPhysics.Basic

/-!
# List of textbooks on relativity — the Shapiro time delay measured with the Viking landers

* Experimental axiom: the post-Newtonian parameter γ (space curvature per unit mass) from the radar
  time delay to the Viking landers on Mars near superior conjunction, γ = 1.000 ± 0.002
  (Reasenberg et al., Astrophys. J. 234, L219 (1979)).
* Within: general relativity, γ = 1.
* Excluded: γ = 0 (no space curvature: only the "Newtonian" half of the delay, the value of a
  corpuscular theory of light in flat space), and γ = 7/8, the Brans–Dicke value for the coupling
  ω = 6 that Dicke favoured in the 1960s (γ = (1 + ω)/(2 + ω)).
* Worked number: the round-trip delay is Δt = 2(1 + γ)(GM☉/c³) ln(4 r_E r_M / b²); its prefactor
  2(1 + γ)GM☉/c³ lies between 19.68 and 19.73 μs for every γ in the bar.
-/

namespace WikiPhysics.ListOfTextbooksOnRelativity

axiom gammaPPN : ℝ
axiom viking1979 : (pm 1.000 0.002).mem gammaPPN

theorem general_relativity_within_error_bar : (pm 1.000 0.002).mem (1 : ℝ) := by
  constructor <;> norm_num

theorem no_curvature_excluded : ¬ (pm 1.000 0.002).mem (0 : ℝ) := by
  rintro ⟨h, _⟩
  change (1.000 : ℝ) - 0.002 ≤ 0 at h
  norm_num at h

theorem brans_dicke_omega6_excluded : ¬ (pm 1.000 0.002).mem ((1 + 6 : ℝ) / (2 + 6)) := by
  rintro ⟨h, _⟩; norm_num at h

/-- GM☉/c³ in seconds (GM☉ = 1.32712440018 × 10²⁰ m³/s², c exact). -/
noncomputable def tSun : ℝ := 1.32712440018e20 / 299792458 ^ 3

theorem tSun_bounds : (4.9254e-6 : ℝ) < tSun ∧ tSun < 4.9255e-6 := by
  unfold tSun; constructor <;> norm_num

/-- Round-trip prefactor 2(1+γ)GM☉/c³ between 19.68 and 19.73 μs. -/
theorem round_trip_prefactor : (1.968e-5 : ℝ) < 2 * (1 + gammaPPN) * tSun ∧ 2 * (1 + gammaPPN) * tSun < 1.973e-5 := by
  obtain ⟨h1, h2⟩ := viking1979
  change (1.000 : ℝ) - 0.002 ≤ gammaPPN at h1
  change gammaPPN ≤ (1.000 : ℝ) + 0.002 at h2
  obtain ⟨t1, t2⟩ := tSun_bounds
  constructor <;> nlinarith

end WikiPhysics.ListOfTextbooksOnRelativity
