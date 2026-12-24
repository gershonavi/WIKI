import WikiPhysics.Basic

/-!
# Baryon acoustic oscillations — the size of the standard ruler

* Experimental axiom: the comoving sound horizon at the baryon drag epoch from Planck 2018
  (TT,TE,EE + lowE + lensing), r_d = 147.09 ± 0.26 Mpc. It is inferred within ΛCDM, not
  measured model-independently; this file does **not** derive it (no integral over the
  expansion history is done here), so all checks are propagation of the given number.
* `ruler_light_years`: r_d is between 479 and 481 million light-years (1 Mpc = 3.26156 Mly).
* `ruler_at_recombination`: divided by 1 + z_d with z_d = 1059.9 the physical size then was
  between 0.1385 and 0.1390 Mpc (about 450 000 light-years).
* `sound_speed`: with R = 3ρ_b/(4ρ_γ) = 0.62 at last scattering, c_s/c = 1/√(3(1 + R)) is between
  0.45 and 0.46 — below c/√3 ≈ 0.577, not "over half the speed of light".
* `acoustic_angle`: r_* = 144.39 Mpc and D_M = 13 870 Mpc (Planck values, taken as given) give
  θ_* = r_*/D_M between 0.01040 and 0.01042 rad, the position of the first CMB acoustic peak.
-/

namespace WikiPhysics.BaryonAcousticOscillations

def barRd : Bar := ⟨147.09 - 0.26, 147.09 + 0.26⟩
axiom rd : ℝ
axiom rd_planck : barRd.mem rd

theorem ruler_light_years (r : ℝ) (hr : barRd.mem r) : 479 < r * 3.26156 ∧ r * 3.26156 < 481 := by
  obtain ⟨h1, h2⟩ := hr
  norm_num [barRd] at h1 h2
  constructor <;> nlinarith

theorem ruler_at_recombination (r : ℝ) (hr : barRd.mem r) :
    0.1385 < r / (1 + 1059.9) ∧ r / (1 + 1059.9) < 0.1390 := by
  obtain ⟨h1, h2⟩ := hr
  norm_num [barRd] at h1 h2
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

theorem sound_speed : (0.45 : ℝ) < 1 / Real.sqrt (3 * (1 + 0.62)) ∧
    1 / Real.sqrt (3 * (1 + 0.62)) < 0.46 := by
  have hs : 0 < Real.sqrt (3 * (1 + 0.62 : ℝ)) := Real.sqrt_pos.mpr (by norm_num)
  have u : Real.sqrt (3 * (1 + 0.62 : ℝ)) < 2.2223 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have l : (2.17 : ℝ) < Real.sqrt (3 * (1 + 0.62)) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  constructor
  · rw [lt_div_iff₀ hs]; nlinarith
  · rw [div_lt_iff₀ hs]; nlinarith

theorem acoustic_angle : (0.01040 : ℝ) < 144.39 / 13870 ∧ (144.39 : ℝ) / 13870 < 0.01042 := by
  constructor <;> norm_num

end WikiPhysics.BaryonAcousticOscillations
