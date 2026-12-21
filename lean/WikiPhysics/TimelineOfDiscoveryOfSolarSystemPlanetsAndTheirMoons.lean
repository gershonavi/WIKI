import WikiPhysics.Basic

/-!
# Timeline of discovery of Solar System planets and their moons — weighing Pluto with Charon

The discovery of Charon (Christy, 1978) made it possible, for the first time, to weigh Pluto
with Kepler's third law.

* Experimental axiom: GM of Pluto, 869.6 ± 1.8 km³/s² (Brozović, Showalter, Jacobson & Buie
  2015, Icarus 246, from the orbits of Pluto's satellites; quoted 1σ).
* Within: Kepler's third law with Charon's orbit (a = 19 596 km, P = 6.3872 d = 551 854.08 s)
  gives GM_total = 4π²a³/P² ≈ 975.5 km³/s²; subtracting GM of Charon, 105.88 km³/s², leaves
  ≈ 869.6 km³/s².
* Excluded: Lowell's "Planet X" (6.6 Earth masses, GM ≈ 2.63 × 10⁶), Kuiper's 1950 estimate
  (0.1 Earth mass, GM ≈ 39 860) and Christy & Harrington's 1978 total mass taken as Pluto's
  (0.0022 Earth mass, GM ≈ 877).
-/

namespace WikiPhysics.TimelineOfDiscoveryOfSolarSystemPlanetsAndTheirMoons

axiom GMPluto : ℝ
axiom brozovic2015 : (pm 869.6 1.8).mem GMPluto

/-- a³/P² for Charon's orbit, km³/s². -/
noncomputable def aCubedOverPSq : ℝ := 19596 ^ 3 / 551854.08 ^ 2

noncomputable def plutoFromKepler : ℝ := 4 * Real.pi ^ 2 * aCubedOverPSq - 105.88

theorem kepler_within_error_bar : (pm 869.6 1.8).mem plutoFromKepler := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have r1 : (24.708 : ℝ) < aCubedOverPSq := by unfold aCubedOverPSq; norm_num
  have r2 : aCubedOverPSq < (24.710 : ℝ) := by unfold aCubedOverPSq; norm_num
  have s1 : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have s2 : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
  unfold plutoFromKepler
  constructor
  · change (869.6 : ℝ) - 1.8 ≤ _; nlinarith
  · change _ ≤ (869.6 : ℝ) + 1.8; nlinarith

theorem lowell_planet_x_excluded : ¬ (pm 869.6 1.8).mem (2630763 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

theorem kuiper_1950_excluded : ¬ (pm 869.6 1.8).mem (39860 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

theorem christy_harrington_total_excluded : ¬ (pm 869.6 1.8).mem (877 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

end WikiPhysics.TimelineOfDiscoveryOfSolarSystemPlanetsAndTheirMoons
