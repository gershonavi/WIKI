import WikiPhysics.Basic

/-!
# Newton's third law / reaction (החוק השלישי של ניוטון)

* **Momentum conservation from the third law.** If F₁₂ = −F₂₁, then d(p₁ + p₂)/dt = F₂₁ + F₁₂ = 0.
* **A jump.** A 70 kg person pushing on the ground with 1.5·mg accelerates upward at 0.5 g; the Earth
  (5.972·10²⁴ kg) receives the same force downward: a = 70 · 9.81 / 5.972·10²⁴, between 1.14·10⁻²² and 1.15·10⁻²² m/s².
* **Sun–Earth barycentre.** AU · m⊕/(m☉ + m⊕) between 449 and 450 km (well inside the Sun).
  The Sun's reflex speed due to the Earth, 29.78 km/s · m⊕/m☉, is between 8.9 and 9.0 cm/s; due to Jupiter
  (13.07 km/s, 1.898·10²⁷ kg) between 12.4 and 12.5 m/s.
* **Experimental axiom.** Lunar laser ranging (Bartlett & van Buren 1986): the difference of active/passive
  gravitational mass ratios of aluminium and iron is S = 0 ± 4·10⁻¹² (units of 1). Newtonian gravity with the third
  law (S = 0) lies inside; a violation at the 10⁻¹⁰ level is excluded.
-/

namespace WikiPhysics.NewtonThirdLaw

theorem momentum_conserved (F12 F21 : ℝ) (h : F12 = -F21) : F21 + F12 = 0 := by linarith

theorem jump : (1.5 : ℝ) * 70 * 9.81 - 70 * 9.81 = 70 * (0.5 * 9.81) ∧
    (1.14e-22 : ℝ) < 70 * 9.81 / 5.972e24 ∧ (70 : ℝ) * 9.81 / 5.972e24 < 1.15e-22 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem barycentre : (449e3 : ℝ) < 1.496e11 * 5.972e24 / (1.989e30 + 5.972e24) ∧
    (1.496e11 : ℝ) * 5.972e24 / (1.989e30 + 5.972e24) < 450e3 := by
  constructor <;> norm_num

theorem reflex_speeds : (0.089 : ℝ) < 29.78e3 * 5.972e24 / 1.989e30 ∧ (29.78e3 : ℝ) * 5.972e24 / 1.989e30 < 0.090 ∧
    (12.4 : ℝ) < 13.07e3 * 1.898e27 / 1.989e30 ∧ (13.07e3 : ℝ) * 1.898e27 / 1.989e30 < 12.5 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Bartlett & van Buren (1986). -/
axiom S : ℝ
axiom S_bound : (pm 0 4e-12).mem S

theorem third_law_within_error_bar : (pm 0 4e-12).mem 0 := by
  constructor <;> norm_num

theorem violation_1e10_excluded : ¬ (pm 0 4e-12).mem 1e-10 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

end WikiPhysics.NewtonThirdLaw
