import Mathlib

/-!
# Cherenkov radiation — קרינת צ'רנקוב

* `angle_from_triangle`: (ct/n)/(βct) = 1/(nβ).
* `no_angle_below_threshold`: if nβ < 1 the required cosine exceeds 1.
* `threshold_gamma_water`: γ² at β = 1/1.333 lies between 1.512² and 1.513²; thresholds for e, μ, p follow
  (`threshold_energies`).
* `angle_within_error_bar`: with the measured refractive index of water as an axiom (1.333 ± 0.003; OUR bar, it covers
  the spread over the blue–red range), the cosine of the limiting angle lies between 0.748 and 0.752.
* `alpha_particle_dark`: an alpha particle with β = 0.052 is below threshold in water.
* `photon_yield`: 2πα·sin²θ·(1/380 − 1/750)·10⁷ lies between 260 and 261 photons per cm.
* `frank_tamm_step`: the algebra of steps 3–4.
* `pion_kaon`: the two cosines at 2 GeV/c in aerogel, through squares of β.

The threshold in air for the three particles and the aerogel index are illustrative values.
-/

namespace WikiPhysics.CherenkovRadiationBasics

noncomputable section

theorem angle_from_triangle (n β c t : ℝ) (hn : n ≠ 0) (hβ : β ≠ 0) (hc : c ≠ 0) (ht : t ≠ 0) :
    (c * t / n) / (β * c * t) = 1 / (n * β) := by
  first | (field_simp; done) | (field_simp; ring)

theorem no_angle_below_threshold (n β : ℝ) (h0 : 0 < n * β) (h : n * β < 1) : 1 < 1 / (n * β) := by
  rw [lt_div_iff₀ h0]; linarith

theorem threshold_gamma_water :
    (1.512 : ℝ) ^ 2 < 1 / (1 - 1 / 1.333 ^ 2) ∧ 1 / (1 - 1 / 1.333 ^ 2) < (1.513 : ℝ) ^ 2 := by
  constructor <;> norm_num

theorem threshold_energies :
    (0.26 : ℝ) < 0.512 * 0.511 ∧ 0.513 * 0.511 < (0.263 : ℝ) ∧ (54 : ℝ) < 0.512 * 105.66 ∧
      0.513 * 105.66 < (54.3 : ℝ) ∧ (480 : ℝ) < 0.512 * 938.27 ∧ 0.513 * 938.27 < (482 : ℝ) := by
  norm_num

/-- refractive index of water in the visible range -/
axiom nWater : ℝ
axiom nWater_bar : |nWater - 1.333| ≤ 0.003

theorem angle_within_error_bar : 0.748 < 1 / nWater ∧ 1 / nWater < 0.752 := by
  have h := abs_le.mp nWater_bar
  have h1 : (1.330 : ℝ) ≤ nWater := by linarith [h.1]
  have h2 : nWater ≤ 1.336 := by linarith [h.2]
  have h0 : 0 < nWater := by linarith
  constructor
  · rw [lt_div_iff₀ h0]; nlinarith
  · rw [div_lt_iff₀ h0]; nlinarith

theorem alpha_particle_dark : (1.333 : ℝ) * 0.052 < 1 := by norm_num

theorem photon_yield :
    (260 : ℝ) < 2 * Real.pi / 137.036 * (1 - 1 / 1.333 ^ 2) * ((1 / 380 - 1 / 750) * 1e7) ∧
      2 * Real.pi / 137.036 * (1 - 1 / 1.333 ^ 2) * ((1 / 380 - 1 / 750) * 1e7) < 261 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have r1 : (82.84 : ℝ) < 2 / 137.036 * (1 - 1 / 1.333 ^ 2) * ((1 / 380 - 1 / 750) * 1e7) := by norm_num
  have r2 : 2 / 137.036 * (1 - 1 / 1.333 ^ 2) * ((1 / 380 - 1 / 750) * 1e7) < (82.85 : ℝ) := by norm_num
  have e : 2 * Real.pi / 137.036 * (1 - 1 / 1.333 ^ 2) * ((1 / 380 - 1 / 750) * 1e7)
      = Real.pi * (2 / 137.036 * (1 - 1 / 1.333 ^ 2) * ((1 / 380 - 1 / 750) * 1e7)) := by ring
  rw [e]
  constructor <;> nlinarith

theorem frank_tamm_step (v L c β : ℝ) (hc : c ≠ 0) (hv : v ≠ 0) (hβ : β = v / c) :
    v ^ 2 * (L / v) / β = c * L := by
  rw [hβ]
  first | (field_simp; done) | (field_simp; ring)

theorem blue_excess : (3.06 : ℝ) < (700 / 400) ^ 2 ∧ ((700 : ℝ) / 400) ^ 2 < 3.07 := by norm_num

/-- β² at 2 GeV/c for the pion and the kaon, and the squared cosines in aerogel, n = 1.05 -/
theorem pion_kaon :
    (0.9546 : ℝ) ^ 2 < 1 / (1.05 ^ 2 * (4 / (4 + 0.1396 ^ 2))) ∧
      1 / (1.05 ^ 2 * (4 / (4 + 0.1396 ^ 2))) < (0.9548 : ℝ) ^ 2 ∧
      (0.9809 : ℝ) ^ 2 < 1 / (1.05 ^ 2 * (4 / (4 + 0.4937 ^ 2))) ∧
      1 / (1.05 ^ 2 * (4 / (4 + 0.4937 ^ 2))) < (0.9811 : ℝ) ^ 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end

end WikiPhysics.CherenkovRadiationBasics
