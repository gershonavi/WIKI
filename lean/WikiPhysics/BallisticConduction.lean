import WikiPhysics.Basic

/-!
# Ballistic conduction — the conductance quantum

Landauer: a ballistic channel with M modes and transmission T has G = (2e²/h)·M·T.

* Experimental axiom: the first conductance plateau of a GaAs quantum point contact
  (van Wees et al. 1988; Wharam et al. 1988), quoted as lying within about 1 % of 2e²/h.
  We state it as G₁ = 77.48 μS with *our* bar ± 1 % (± 0.77 μS); the reports give the plateaus
  as "within 1 %", not a value with a standard error.
* `G0_within`: the theory value 2e²/h (from the exact SI e and h) lies in the bar.
* `spinless_excluded`: a channel without spin degeneracy, e²/h, is excluded.
* `two_modes_excluded`: two modes, 4e²/h, are excluded for the first plateau.
* `resistance_per_mode`: h/(2e²) is between 12906.40 and 12906.41 Ω.
* `sharvin_modes`, `sharvin_resistance`: a circular copper contact of radius 5 nm
  (k_F a = 68) has (k_F a)²/4 = 1156 modes and R ≈ 11.16 Ω.
* `cnt_ballisticity`: λ = 0.75 μm and L = 100 nm give T = λ/(λ + L) between 0.88 and 0.89.
-/

namespace WikiPhysics.BallisticConduction

noncomputable def G0 : ℝ := 2 * e ^ 2 / h

def barG : Bar := ⟨77.48e-6 - 0.77e-6, 77.48e-6 + 0.77e-6⟩
axiom G1 : ℝ
axiom G1_measured : barG.mem G1

theorem G0_within : barG.mem G0 := by
  unfold Bar.mem G0 barG e h
  constructor <;> norm_num

theorem spinless_excluded : ¬ barG.mem (G0 / 2) := by
  unfold Bar.mem G0 barG e h
  rintro ⟨h1, -⟩; norm_num at h1

theorem two_modes_excluded : ¬ barG.mem (2 * G0) := by
  unfold Bar.mem G0 barG e h
  rintro ⟨-, h2⟩; norm_num at h2

theorem resistance_per_mode : (12906.40 : ℝ) < h / (2 * e ^ 2) ∧ h / (2 * e ^ 2) < 12906.41 := by
  unfold e h; constructor <;> norm_num

theorem sharvin_modes : (68 : ℝ) ^ 2 / 4 = 1156 := by norm_num

theorem sharvin_resistance : (11.16 : ℝ) < h / (2 * e ^ 2) / 1156 ∧ h / (2 * e ^ 2) / 1156 < 11.17 := by
  unfold e h; constructor <;> norm_num

theorem cnt_ballisticity : (0.88 : ℝ) < 0.75 / (0.75 + 0.1) ∧ (0.75 : ℝ) / (0.75 + 0.1) < 0.89 := by
  constructor <;> norm_num

end WikiPhysics.BallisticConduction
