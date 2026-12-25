import WikiPhysics.Basic

/-!
# Index cycle (מחזור האינדקס)

**No experimental axiom.** The article's numbers (a Rossby zonal index from 500 hPa heights,
the meaning of one unit of Blinova's index, Eady growth rate and wavelength) are
evaluations with typical inputs.

Exact checks:
* `geostrophic_index`: `u = g ΔZ/(f Δy)` with `ΔZ = 300 m` between 35° and 55°N
  (`Δy = 20·111.2 km`), `f = 1.0313·10⁻⁴ s⁻¹`: `u ∈ (12.8, 12.9)` m/s; halving ΔZ halves u;
* `blinova_unit`: one unit of Blinova's index, a relative angular velocity of `10⁻³ Ω`,
  gives at 60° latitude the speed `10⁻³ Ω R cos 60° ∈ (0.232, 0.233)` m/s;
* `coriolis_45`: `f = 2Ω sin 45° = √2 Ω ∈ (1.0312, 1.0313)·10⁻⁴ s⁻¹`;
* `eady_numbers`: with `fΛ/N = 1e-4·3e-3/0.01` and the maximal Eady factor 0.3098, the
  e-folding time `1/σ ∈ (1.24, 1.25)` days.
-/

namespace WikiPhysics.IndexCycle

theorem geostrophic_index :
    (12.8:ℝ) < 9.81 * 300 / (1.0313e-4 * (20 * 111.2e3)) ∧
      9.81 * 300 / (1.0313e-4 * (20 * 111.2e3)) < (12.9:ℝ) := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem half_index (g Z f dy : ℝ) : g * (Z / 2) / (f * dy) = (g * Z / (f * dy)) / 2 := by ring

theorem blinova_unit :
    (0.232:ℝ) < 1e-3 * 7.292115e-5 * 6.371e6 * Real.cos (Real.pi / 3) ∧
      1e-3 * 7.292115e-5 * 6.371e6 * Real.cos (Real.pi / 3) < (0.233:ℝ) := by
  rw [Real.cos_pi_div_three]; constructor <;> norm_num

theorem coriolis_45 :
    (1.0312e-4:ℝ) < 2 * 7.292115e-5 * Real.sin (Real.pi / 4) ∧
      2 * 7.292115e-5 * Real.sin (Real.pi / 4) < (1.0313e-4:ℝ) := by
  rw [Real.sin_pi_div_four]
  have s1 : (1.41421:ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt 2 < (1.41422:ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> nlinarith

theorem eady_numbers :
    (1.24:ℝ) < 1 / (0.3098 * (1e-4 * 3e-3 / 0.01)) / 86400 ∧
      1 / (0.3098 * (1e-4 * 3e-3 / (0.01:ℝ))) / 86400 < 1.25 := by
  constructor <;> norm_num

end WikiPhysics.IndexCycle
