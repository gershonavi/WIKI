import WikiPhysics.Basic

/-!
# Moldavite — the age of the Ries impact and the flight of the melt

* Experimental axiom: the ⁴⁰Ar/³⁹Ar age of moldavites, and so of the Nördlinger Ries impact,
  14.808 ± 0.038 Ma (2σ, including all external uncertainties; Schmieder et al., Geochim.
  Cosmochim. Acta 220, 146 (2018)).
* Within (overlap check, honest note: the two studies used different monitor-age
  calibrations): Di Vincenzo (2022), 14.7486 ± 0.025 Ma with the Fish Canyon sanidine age
  28.201 Ma, overlaps the bar (common value 14.772).
* Excluded: Di Vincenzo's recalculation with the astronomically calibrated Fish Canyon age
  28.176 Ma, 14.7355 ± 0.013 Ma (no overlap), and the round values 15 Ma and 14.7 Ma quoted in
  the English article.
* Calculations: minimum launch speed √(Rg) and flight time for 450 km; radiative cooling
  time-scale of a molten droplet; Gladstone–Dale constants from the refractive index and
  density ranges; kinetic energy of a 1.5 km stony impactor at 20 km/s.
-/

namespace WikiPhysics.Moldavite

axiom riesAge : ℝ
axiom schmieder2018 : (pm 14.808 0.038).mem riesAge

theorem divincenzo_overlaps_error_bar :
    ∃ x : ℝ, (pm 14.808 0.038).mem x ∧ (pm 14.7486 0.025).mem x :=
  ⟨14.772, by unfold pm Bar.mem; constructor <;> constructor <;> norm_num⟩

theorem astronomical_calibration_excluded :
    ¬ ∃ x : ℝ, (pm 14.808 0.038).mem x ∧ (pm 14.7355 0.013).mem x := by
  rintro ⟨x, hx1, hx2⟩
  unfold pm Bar.mem at hx1 hx2
  obtain ⟨h1, _⟩ := hx1
  obtain ⟨_, h4⟩ := hx2
  norm_num at h1 h4
  linarith

theorem fifteen_excluded : ¬ (pm 14.808 0.038).mem (15 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem fourteen_seven_excluded : ¬ (pm 14.808 0.038).mem (14.7 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

/-- v² = R g for R = 450 km: v between 2100 and 2102 m/s. -/
theorem launch_speed :
    (2100 : ℝ) ^ 2 < 450e3 * 9.81 ∧ (450e3 : ℝ) * 9.81 < 2102 ^ 2 := by
  constructor <;> norm_num

/-- Flight time 2 v sin45°/g with v = 2101, sin 45° ≈ 0.70711 (s). -/
theorem flight_time :
    (302 : ℝ) < 2 * 2101 * 0.70711 / 9.81 ∧ (2 : ℝ) * 2101 * 0.70711 / 9.81 < 304 := by
  constructor <;> norm_num

/-- Cooling time-scale ρ c r / (3 ε σ T³), r = 5 mm, T = 2000 K (s). -/
theorem cooling_time :
    (11 : ℝ) < 2400 * 1200 * 0.005 / (3 * 0.9 * 5.670374419e-8 * 2000 ^ 3) ∧
      (2400 : ℝ) * 1200 * 0.005 / (3 * 0.9 * 5.670374419e-8 * 2000 ^ 3) < 12 := by
  constructor <;> norm_num

theorem gladstone_dale :
    (0.206 : ℝ) < (1.48 - 1) / 2.32 ∧ (1.48 - 1 : ℝ) / 2.32 < 0.207 ∧
      (0.226 : ℝ) < (1.54 - 1) / 2.38 ∧ (1.54 - 1 : ℝ) / 2.38 < 0.227 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- E = ½ ρ (4/3) π r³ v², r = 750 m, ρ = 3000, v = 2e4; in megatons TNT (4.184e15 J). -/
theorem impact_energy :
    (2.4e5 : ℝ) < 0.5 * 3000 * (4 / 3) * Real.pi * 750 ^ 3 * (2e4) ^ 2 / 4.184e15 ∧
      0.5 * 3000 * (4 / 3) * Real.pi * 750 ^ 3 * (2e4) ^ 2 / 4.184e15 < (2.6e5 : ℝ) := by
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  constructor <;> nlinarith

end WikiPhysics.Moldavite
