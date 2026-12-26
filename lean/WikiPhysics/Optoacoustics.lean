import WikiPhysics.Basic

/-!
# Optoacoustics (אופטואקוסטיקה)

**No experimental axiom.** The file checks the worked examples:
* photoacoustic imaging: initial pressure `p₀ = Γ μ_a F` with `Γ = 0.12`, `μ_a = 100 m⁻¹`,
  `F = 100 J/m²` gives `p₀ = 1200 Pa`;
* stress confinement for a 100 μm absorber in tissue (`c = 1500 m/s`): `d/c ≈ 66.7 ns`;
* non-resonant gas cell: `δp = (γ − 1) α P₀/(V ω)` for `γ = 1.4`, `α = 10⁻³ m⁻¹`,
  `P₀ = 0.1 W`, `V = 10⁻⁵ m³`, `f = 1 kHz`: between 0.63 and 0.64 mPa.
-/

namespace WikiPhysics.Optoacoustics

open Real

theorem p0_example : (0.12:ℝ) * 100 * 100 = 1200 := by norm_num

theorem confinement : (6.66e-8:ℝ) < 100e-6 / 1500 ∧ (100e-6:ℝ) / 1500 < 6.67e-8 := by
  constructor <;> norm_num

theorem gas_cell : (6.3e-4:ℝ) < (1.4 - 1) * 1e-3 * 0.1 / (1e-5 * (2 * π * 1000)) ∧
    (1.4 - 1) * 1e-3 * 0.1 / (1e-5 * (2 * π * 1000)) < (6.4e-4:ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : (0:ℝ) < 1e-5 * (2 * π * 1000) := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

end WikiPhysics.Optoacoustics
