import WikiPhysics.Basic

/-!
# Anglo-Saxon glass — the density of soda-lime glass and hydrostatic weighing

Anglo-Saxon glass is a soda-lime-silica glass, like modern window glass.

* Experimental axiom: certified mass density of the NIST soda-lime glass standard SRM 1826b at
  20 °C, 2548.668 ± 0.032 kg/m³ (hydrostatic weighing, expanded uncertainty).
* Within (consistency only, not an independent measurement): weighing a 25 g piece in water
  (ρ_w = 998.2067 kg/m³ at 20 °C) and applying ρ = ρ_w m/(m − m_app) returns a value inside the
  bar for every density in the bar — the principle of the measurement is self-consistent.
* Excluded: fused silica (2201 kg/m³) — removing soda and lime changes the density by 14 % —
  and the rounded handbook value 2500 kg/m³.
* Calculation: the apparent mass of a 25 g piece in water lies between 15.2084 and 15.2087 g.
-/

namespace WikiPhysics.AngloSaxonGlass

axiom rho : ℝ
axiom srm1826b : (pm 2548.668 0.032).mem rho

/-- Apparent mass (g) in water of a 25 g piece of glass of density r. -/
noncomputable def apparent (r : ℝ) : ℝ := 25 * (1 - 998.2067 / r)

theorem apparent_window : 15.2084 < apparent rho ∧ apparent rho < 15.2087 := by
  obtain ⟨h1, h2⟩ := srm1826b
  change (2548.668 : ℝ) - 0.032 ≤ rho at h1
  change rho ≤ (2548.668 : ℝ) + 0.032 at h2
  have hr : 0 < rho := by linarith
  unfold apparent
  have e : 25 * (1 - 998.2067 / rho) = 25 - 24955.1675 / rho := by ring
  rw [e]
  constructor
  · have : 24955.1675 / rho < 9.7916 := by rw [div_lt_iff₀ hr]; nlinarith
    linarith
  · have : 9.7913 < 24955.1675 / rho := by rw [lt_div_iff₀ hr]; nlinarith
    linarith

/-- Hydrostatic weighing recovers the density exactly. -/
theorem hydrostatic_recovers (r : ℝ) (hr : 998.2067 < r) :
    998.2067 * 25 / (25 - apparent r) = r := by
  have hne : r ≠ 0 := (by linarith : (0 : ℝ) < r).ne'
  unfold apparent
  have hden : (25 : ℝ) - 25 * (1 - 998.2067 / r) = 25 * 998.2067 / r := by ring
  rw [hden]
  field_simp

theorem hydrostatic_within_error_bar : (pm 2548.668 0.032).mem (998.2067 * 25 / (25 - apparent rho)) := by
  obtain ⟨h1, _⟩ := srm1826b
  change (2548.668 : ℝ) - 0.032 ≤ rho at h1
  rw [hydrostatic_recovers rho (by linarith)]
  exact srm1826b

theorem fused_silica_excluded : ¬ (pm 2548.668 0.032).mem (2201 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

theorem handbook_2500_excluded : ¬ (pm 2548.668 0.032).mem (2500 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

end WikiPhysics.AngloSaxonGlass
