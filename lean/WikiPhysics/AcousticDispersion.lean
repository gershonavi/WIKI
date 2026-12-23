import WikiPhysics.Basic

/-!
# Acoustic dispersion — the broadband transmission (substitution) method

* Experimental axiom: speed of sound in pure water at 20 °C, c_w = 1482.36 ± 0.015 m/s
  (Del Grosso & Mader 1972), the reference velocity of the method.
* Within: a specimen of thickness d placed in the water path advances the pulse by Δt; then
  1/c_s = 1/c_w − Δt/d. For Δt/d = 2.746·10⁻⁴ s/m (a 5 mm plate advancing the pulse by
  1.373 µs) the specimen velocity c_s = c_w/(1 − 2.746·10⁻⁴·c_w) lies in 2500.00 ± 0.05 m/s for
  every c_w in the bar. This propagates the reference bar only; Δt and d are taken as exact.
* Excluded: forgetting the water that the plate replaced, c = d/Δt ≈ 3642 m/s.
* Calculations: phase velocity from a phase spectrum, c(f) = c_w/(1 + c_w·Δφ(f)/(2πfd)) with
  the sign convention Δφ = φ_water − φ_specimen < 0 for a faster specimen; the Kramers–Kronig
  (O'Donnell) dispersion for attenuation linear in frequency: with α₀ = 0.5 dB cm⁻¹ MHz⁻¹ the
  slowness changes by α₀·ln 10/π² ≈ 1.343·10⁻⁶ s/m per decade (≈ 3.2 m/s at 1540 m/s).
-/

namespace WikiPhysics.AcousticDispersion

axiom cWater : ℝ
axiom delGrossoMader : (pm 1482.36 0.015).mem cWater

theorem specimen_velocity_within_error_bar (c : ℝ) (hc : (pm 1482.36 0.015).mem c) :
    (pm 2500 0.05).mem (c / (1 - 2.746e-4 * c)) := by
  unfold pm Bar.mem at *; obtain ⟨h1, h2⟩ := hc
  have hpos : 0 < 1 - 2.746e-4 * c := by nlinarith
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith

/-- 1/c_s = 1/c_w − k is the same as c_s = c_w/(1 − k c_w). -/
theorem slowness_form (c k : ℝ) (hc : c ≠ 0) (hk : 1 - k * c ≠ 0) :
    1 / (1 / c - k) = c / (1 - k * c) := by
  have : 1 / c - k = (1 - k * c) / c := by field_simp <;> ring
  rw [this, one_div_div]

theorem naive_excluded : ¬ (pm 2500 0.05).mem (1 / 2.746e-4 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem kramers_kronig_decade (L p : ℝ) (hL : 2.302585 < L ∧ L < 2.302586) (hp : 3.14159 < p ∧ p < 3.1416) :
    1.342e-6 ≤ 5.7564e-6 * L / p ^ 2 ∧ 5.7564e-6 * L / p ^ 2 ≤ 1.344e-6 := by
  obtain ⟨h1, h2⟩ := hL; obtain ⟨h3, h4⟩ := hp
  have hp2 : 0 < p ^ 2 := pow_pos (by linarith) 2
  constructor
  · rw [le_div_iff₀ hp2]; nlinarith
  · rw [div_le_iff₀ hp2]; nlinarith

end WikiPhysics.AcousticDispersion
