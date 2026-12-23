import WikiPhysics.Basic

/-!
# Acoustic paramagnetic resonance — resonance field for a free-electron spin

* Experimental axiom: free-electron g-factor magnitude, CODATA 2018:
  g = 2.00231930436256 ± 0.00000000000035.
* Within: the resonance condition hf = gμ_B B with h exact and μ_B = 9.2740100783·10⁻²⁴ J/T
  (CODATA 2018 central value; its relative uncertainty 3·10⁻¹⁰ is negligible here) gives, at
  f = 100 MHz, B = hf/(gμ_B) in [3.568248e-3, 3.568249e-3] T (35.68 G) for every g in the bar.
  This propagates the bar; it does not test the resonance condition.
* Excluded: 33 G (3.3·10⁻³ T), the value quoted for 100 MHz in the English article, and the value
  obtained with g = 2 exactly (3.5724·10⁻³ T) — at this precision the anomalous moment g − 2 shows.
* Calculations: at 100 GHz the field is 1000 times larger, 3.568 T (35 680 G).
-/

namespace WikiPhysics.AcousticParamagneticResonance

axiom gElectron : ℝ
axiom codata2018_g : (pm 2.00231930436256 0.00000000000035).mem gElectron

noncomputable def resField (g f : ℝ) : ℝ := 6.62607015e-34 * f / (g * 9.2740100783e-24)

theorem field_100MHz_within_error_bar (g : ℝ) (hg : (pm 2.00231930436256 0.00000000000035).mem g) :
    3.568248e-3 ≤ resField g 1e8 ∧ resField g 1e8 ≤ 3.568249e-3 := by
  unfold resField; unfold pm Bar.mem at hg; obtain ⟨h1, h2⟩ := hg
  have hpos : 0 < g * 9.2740100783e-24 := by nlinarith
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith

theorem gauss_33_excluded (g : ℝ) (hg : (pm 2.00231930436256 0.00000000000035).mem g) :
    resField g 1e8 ≠ 3.3e-3 := by
  have := (field_100MHz_within_error_bar g hg).1; intro h; rw [h] at this; norm_num at this

theorem g_two_excluded : ¬ (resField 2 1e8 ≤ 3.568249e-3) := by
  unfold resField; rw [div_le_iff₀ (by norm_num)]; norm_num

theorem field_100GHz (g : ℝ) (hg : (pm 2.00231930436256 0.00000000000035).mem g) :
    3.568248 ≤ resField g 1e11 ∧ resField g 1e11 ≤ 3.568249 := by
  have e : resField g 1e11 = 1000 * resField g 1e8 := by unfold resField; ring
  rw [e]; obtain ⟨h1, h2⟩ := field_100MHz_within_error_bar g hg
  constructor <;> linarith

end WikiPhysics.AcousticParamagneticResonance
