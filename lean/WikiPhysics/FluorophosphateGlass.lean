import WikiPhysics.Basic

/-!
# Fluorophosphate glass — dispersion of SCHOTT N-FK51A from its Sellmeier formula

* Experimental axiom: the catalog Abbe number of the fluorophosphate crown N-FK51A,
  ν_d = 84.47, read with the rounding of its last digit (± 0.005). This is a weak, rounding-only
  bar — the melt-to-melt tolerance is larger — and it is stated honestly as such.
* Within: ν_d = (n_d − 1)/(n_F − n_C) computed from the catalog Sellmeier coefficients
  (B₁ = 0.971247817, B₂ = 0.216901417, B₃ = 0.904651666, C₁ = 0.00472301995,
  C₂ = 0.0153575612, C₃ = 168.68133 μm²) at the d, F and C lines: 84.4665–84.4695. The
  coefficients are a fit to the same measurements, so this is a consistency check, but it is
  a non-trivial one: three square roots and a difference of 0.00576.
* Excluded: the borosilicate crown N-BK7 (64.17) and calcium fluoride (95).
* Calculations: n_d, n_F, n_C, n_g to 10⁻⁷ (via bounds on n²); the relative partial dispersion
  P_g,F = 0.5358–0.5360, and its deviation from Schott's "normal line"
  0.6438 − 0.001682 ν_d, ΔP_g,F between 0.03 and 0.04 — the *anomalous partial dispersion*
  that makes the glass useful in apochromats.
-/

namespace WikiPhysics.FluorophosphateGlass

axiom abbe : ℝ
axiom schott_catalog : (pm 84.47 0.005).mem abbe

/-- Sellmeier n²(λ), λ in μm. -/
noncomputable def nsq (l : ℝ) : ℝ :=
  1 + 0.971247817 * l ^ 2 / (l ^ 2 - 0.00472301995) + 0.216901417 * l ^ 2 / (l ^ 2 - 0.0153575612)
    + 0.904651666 * l ^ 2 / (l ^ 2 - 168.68133)

noncomputable def nd : ℝ := Real.sqrt (nsq 0.5875618)
noncomputable def nF : ℝ := Real.sqrt (nsq 0.4861327)
noncomputable def nC : ℝ := Real.sqrt (nsq 0.6562725)
noncomputable def ng : ℝ := Real.sqrt (nsq 0.4358343)

lemma sqrt_between {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : a ^ 2 < x) (h2 : x < b ^ 2) :
    a < Real.sqrt x ∧ Real.sqrt x < b := by
  have hx : 0 ≤ x := le_trans (sq_nonneg a) h1.le
  constructor
  · have h := Real.sqrt_lt_sqrt (sq_nonneg a) h1
    rwa [Real.sqrt_sq ha] at h
  · have h := Real.sqrt_lt_sqrt hx h2
    rwa [Real.sqrt_sq hb] at h

lemma nd_bounds : 1.4865610 < nd ∧ nd < 1.4865612 := by
  unfold nd; apply sqrt_between <;> norm_num [nsq]

lemma nF_bounds : 1.4905574 < nF ∧ nF < 1.4905575 := by
  unfold nF; apply sqrt_between <;> norm_num [nsq]

lemma nC_bounds : 1.4847971 < nC ∧ nC < 1.4847972 := by
  unfold nC; apply sqrt_between <;> norm_num [nsq]

lemma ng_bounds : 1.4936443 < ng ∧ ng < 1.4936444 := by
  unfold ng; apply sqrt_between <;> norm_num [nsq]

theorem sellmeier_abbe_within_error_bar : (pm 84.47 0.005).mem ((nd - 1) / (nF - nC)) := by
  obtain ⟨d1, d2⟩ := nd_bounds
  obtain ⟨f1, f2⟩ := nF_bounds
  obtain ⟨c1, c2⟩ := nC_bounds
  have hpos : 0 < nF - nC := by linarith
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith

theorem nbk7_excluded : ¬ (pm 84.47 0.005).mem (64.17 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

theorem calcium_fluoride_excluded : ¬ (pm 84.47 0.005).mem (95 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

theorem partial_dispersion_gF :
    0.5358 < (ng - nF) / (nF - nC) ∧ (ng - nF) / (nF - nC) < 0.5360 := by
  obtain ⟨f1, f2⟩ := nF_bounds
  obtain ⟨c1, c2⟩ := nC_bounds
  obtain ⟨g1, g2⟩ := ng_bounds
  have hpos : 0 < nF - nC := by linarith
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

/-- Deviation from the normal line, using ν_d ∈ [84.465, 84.475] and P_g,F ∈ (0.5358, 0.5360). -/
theorem anomalous_partial_dispersion :
    (0.03 : ℝ) < 0.5358 - (0.6438 - 0.001682 * 84.465) ∧ (0.5360 : ℝ) - (0.6438 - 0.001682 * 84.475) < 0.04 := by
  constructor <;> norm_num

end WikiPhysics.FluorophosphateGlass
