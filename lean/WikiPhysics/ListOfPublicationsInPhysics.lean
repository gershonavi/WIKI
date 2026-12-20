import WikiPhysics.Basic

/-!
# List of publications in physics — weighing Jupiter with Kepler's third law (Principia, Book III)

Galileo discovered Jupiter's four large moons (1610); Kepler's *Harmonice Mundi* (1619) gave the
third law; Newton's *Principia* (1687) turned it into a balance: G M = 4π² a³ / T².

* Experimental axiom: Jupiter's gravitational parameter (planet alone), from the JPL satellite
  ephemeris JUP365: GM_J = 126 686 531.9 ± 0.42 km³/s².
* Within (theory window): Io's mean distance a = 421 700 km and period T = 1.769137786 d give
  4π²a³/T² = 126 712 600 km³/s², within 0.1 % of GM_J. **Honesty note:** this is a theory window,
  not the experimental bar: the point-mass Kepler law ignores Jupiter's oblateness
  (J₂ ≈ 0.0147, which speeds up Io's mean motion by ≈ (3/2) J₂ (R/a)² ≈ 6 × 10⁻⁴), Io's own mass
  (GM_Io/GM_J ≈ 5 × 10⁻⁵) and the rounding of a; the bar of ±0.42 km³/s² is far too narrow for it.
* Excluded: Newton's own value in the *Principia*, Jupiter = 1/1067 of the Sun's mass, i.e.
  GM_Sun/1067 = 124 379 044 km³/s², 1.8 % low (it also lies outside the 0.1 % window).
-/

namespace WikiPhysics.ListOfPublicationsInPhysics

axiom gmJ : ℝ
axiom jup365 : (pm 126686531.9 0.42).mem gmJ

/-- a³/T² for Io, in km³/s² (a = 421 700 km, T = 1.769137786 d). -/
def kIo : ℚ := 421700 ^ 3 / (1.769137786 * 86400) ^ 2

theorem kIo_bounds : (3209660 : ℚ) < kIo ∧ kIo < 3209670 := by
  unfold kIo; constructor <;> norm_num

/-- Io's Kepler estimate 4π² a³/T² lies within 0.1 % of Jupiter's GM. -/
theorem io_within_theory_window :
    0.999 * gmJ < 4 * Real.pi ^ 2 * (kIo : ℝ) ∧ 4 * Real.pi ^ 2 * (kIo : ℝ) < 1.001 * gmJ := by
  obtain ⟨h1, h2⟩ := jup365
  change (126686531.9 : ℝ) - 0.42 ≤ gmJ at h1
  change gmJ ≤ (126686531.9 : ℝ) + 0.42 at h2
  obtain ⟨k1, k2⟩ := kIo_bounds
  have k1' : (3209660 : ℝ) < (kIo : ℝ) := by exact_mod_cast k1
  have k2' : (kIo : ℝ) < 3209670 := by exact_mod_cast k2
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hp0 : (0 : ℝ) < Real.pi := Real.pi_pos
  have q1 : (9.8696 : ℝ) < Real.pi ^ 2 := by nlinarith
  have q2 : Real.pi ^ 2 < (9.86961 : ℝ) := by nlinarith
  constructor <;> nlinarith

theorem newton_principia_excluded : ¬ (pm 126686531.9 0.42).mem ((132712440018 : ℝ) / 1067) := by
  rintro ⟨h, _⟩
  change (126686531.9 : ℝ) - 0.42 ≤ _ at h
  rw [le_div_iff₀ (by norm_num)] at h
  norm_num at h

/-- Newton's value is also outside the 0.1 % theory window: it is more than 1.5 % low. -/
theorem newton_more_than_1p5_percent_low : (132712440018 : ℝ) / 1067 < 0.985 * gmJ := by
  obtain ⟨h1, _⟩ := jup365
  change (126686531.9 : ℝ) - 0.42 ≤ gmJ at h1
  rw [div_lt_iff₀ (by norm_num)]
  nlinarith

end WikiPhysics.ListOfPublicationsInPhysics
