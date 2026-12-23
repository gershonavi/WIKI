import WikiPhysics.Basic

/-!
# Acoustic microscopy — wavelength, gating time and echo strength in water coupling

* Experimental axiom: speed of sound in pure water at 20 °C, c = 1482.36 ± 0.015 m/s
  (Del Grosso & Mader 1972); water is the usual coupling fluid of a scanning acoustic microscope.
* Within (all propagate the bar):
  - at 100 MHz the wavelength in water c/f lies in [14.82345, 14.82375] µm;
  - the round-trip time through a 1 mm water path, 2·10⁻³/c, lies in [1.349186, 1.349214] µs;
  - with Z_w = 998.207·c and silicon Z_Si = 2329·8433 Pa·s/m, the pressure (amplitude)
    reflection coefficient R = (Z_Si − Z_w)/(Z_Si + Z_w) lies in [0.85987, 0.85988], and the
    reflected energy fraction R² lies in [0.73938, 0.73940].
* Excluded: reading R itself as the reflected energy fraction (0.86 is not in [0.73938, 0.73940]).
* Calculations: a mould-compound/air delamination (Z = 1900·3500 vs 413 Pa·s/m) reflects with
  R < −0.9998 — essentially total reflection with inverted phase.
-/

namespace WikiPhysics.AcousticMicroscopy

axiom cWater : ℝ
axiom delGrossoMader : (pm 1482.36 0.015).mem cWater

theorem wavelength_100MHz (c : ℝ) (hc : (pm 1482.36 0.015).mem c) :
    1.482345e-5 ≤ c / 1e8 ∧ c / 1e8 ≤ 1.482375e-5 := by
  unfold pm Bar.mem at hc; obtain ⟨h1, h2⟩ := hc
  constructor
  · rw [le_div_iff₀ (by norm_num)]; linarith
  · rw [div_le_iff₀ (by norm_num)]; linarith

theorem gating_time (c : ℝ) (hc : (pm 1482.36 0.015).mem c) :
    1.349186e-6 ≤ 2e-3 / c ∧ 2e-3 / c ≤ 1.349214e-6 := by
  unfold pm Bar.mem at hc; obtain ⟨h1, h2⟩ := hc
  have hpos : 0 < c := by linarith
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith

noncomputable def reflSi (c : ℝ) : ℝ :=
  (2329 * 8433 - 998.207 * c) / (2329 * 8433 + 998.207 * c)

theorem reflection_within_error_bar (c : ℝ) (hc : (pm 1482.36 0.015).mem c) :
    0.85987 ≤ reflSi c ∧ reflSi c ≤ 0.85988 := by
  unfold reflSi; unfold pm Bar.mem at hc; obtain ⟨h1, h2⟩ := hc
  have hpos : 0 < 2329 * 8433 + 998.207 * c := by nlinarith
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith

theorem energy_fraction (c : ℝ) (hc : (pm 1482.36 0.015).mem c) :
    0.73938 ≤ reflSi c ^ 2 ∧ reflSi c ^ 2 ≤ 0.73940 := by
  obtain ⟨h1, h2⟩ := reflection_within_error_bar c hc
  constructor <;> nlinarith

theorem amplitude_as_energy_excluded (c : ℝ) (hc : (pm 1482.36 0.015).mem c) :
    reflSi c ^ 2 ≠ 0.86 := by
  have := (energy_fraction c hc).2; intro h; rw [h] at this; norm_num at this

theorem delamination : ((413 : ℝ) - 1900 * 3500) / (413 + 1900 * 3500) < -0.9998 := by
  rw [div_lt_iff₀ (by norm_num)]; norm_num

end WikiPhysics.AcousticMicroscopy
