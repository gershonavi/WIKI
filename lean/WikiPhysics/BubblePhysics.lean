import WikiPhysics.Basic

/-!
# Bubble (physics) (בועה (פיזיקה))

**No experimental axiom.** The article's numbers (Laplace pressures, Minnaert frequency of a
1 mm bubble, Rayleigh collapse time) are evaluations of the formulas with standard material
constants of water (`σ = 0.0720 N/m`, `ρ = 998 kg/m³`, `P₀ = 101325 Pa`, `γ = 1.4`); they are
not compared with a published measurement. Exact checks:
* Young–Laplace from the energy balance: the surface-energy derivative `σ · 8πR` equals the
  work `ΔP · 4πR²` iff `ΔP = 2σ/R` (both derivatives as `HasDerivAt`);
* Minnaert: `ω² = 3γP₀/(ρR²)` follows from the effective mass `4πρR³` and stiffness
  `12πγP₀R` of the breathing mode; the surface-tension formula reduces to it when `σ = 0`;
* for `R = 1 mm` the Minnaert frequency lies between 3.2 and 3.3 kHz;
* Laplace pressure of a 1 µm bubble: 1.44e5 Pa; of a 5 cm soap bubble (σ = 0.025): 2 Pa;
* the Hadamard–Rybczynski rise speed is 3/2 of the Stokes (rigid-sphere) speed;
* Rayleigh collapse time `0.915 R₀ √(ρ/Δp)` for 1 mm and 1 bar: between 91 and 92 µs.
-/

namespace WikiPhysics.BubblePhysics

open Real

theorem surface_energy_deriv (σ R : ℝ) :
    HasDerivAt (fun r => σ * (4 * π * r ^ 2)) (σ * (8 * π * R)) R := by
  have h := ((hasDerivAt_pow 2 R).const_mul (4 * π)).const_mul σ
  convert h using 1; push_cast; ring

theorem volume_deriv (R : ℝ) :
    HasDerivAt (fun r => 4 / 3 * π * r ^ 3) (4 * π * R ^ 2) R := by
  have h := (hasDerivAt_pow 3 R).const_mul (4 / 3 * π)
  convert h using 1; push_cast; ring

theorem young_laplace (σ R ΔP : ℝ) (hR : 0 < R) :
    σ * (8 * π * R) = ΔP * (4 * π * R ^ 2) ↔ ΔP = 2 * σ / R := by
  have hpi := Real.pi_pos
  constructor
  · intro h
    rw [eq_div_iff hR.ne']
    have h4 : 0 < 4 * π * R := by positivity
    have : (ΔP * R - 2 * σ) * (4 * π * R) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp this with h1 | h1
    · linarith
    · linarith
  · intro h; rw [h]; field_simp; ring

/-- Breathing mode: `m_eff ω² = k` with `m_eff = 4πρR³`, `k = 12πγP₀R`. -/
theorem minnaert (ρ γ P₀ R : ℝ) (hρ : 0 < ρ) (hR : 0 < R) :
    (12 * π * γ * P₀ * R) / (4 * π * ρ * R ^ 3) = 3 * γ * P₀ / (ρ * R ^ 2) := by
  have hpi := Real.pi_pos.ne'
  field_simp; ring

theorem surface_tension_limit (ρ γ P₀ R : ℝ) :
    (3 * γ * (P₀ + 2 * 0 / R) - 2 * 0 / R) / (ρ * R ^ 2) = 3 * γ * P₀ / (ρ * R ^ 2) := by
  simp

/-- `f² = 3γP₀/(4π²ρR²)` for `R = 1 mm` between 3200² and 3300². -/
theorem minnaert_1mm :
    (3200:ℝ) ^ 2 < 3 * 1.4 * 101325 / (4 * π ^ 2 * 998 * (1e-3) ^ 2) ∧
      3 * 1.4 * 101325 / (4 * π ^ 2 * 998 * (1e-3) ^ 2) < (3300:ℝ) ^ 2 := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  have hp1 : (3.14:ℝ) ^ 2 < π ^ 2 := by nlinarith
  have hp2 : π ^ 2 < (3.15:ℝ) ^ 2 := by nlinarith
  have hpos : (0:ℝ) < 4 * π ^ 2 * 998 * (1e-3) ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

theorem laplace_1um : 2 * (0.0720:ℝ) / 1e-6 = 1.44e5 := by norm_num
theorem soap_5cm : 4 * (0.025:ℝ) / 0.05 = 2 := by norm_num

theorem hadamard_over_stokes (ρ g R μ : ℝ) (hμ : μ ≠ 0) (hρ : ρ ≠ 0) (hg : g ≠ 0) (hR : R ≠ 0) :
    (ρ * g * R ^ 2 / (3 * μ)) / (2 * ρ * g * R ^ 2 / (9 * μ)) = 3 / 2 := by
  field_simp; ring

theorem rayleigh_collapse :
    (91e-6:ℝ) < 0.915e-3 * Real.sqrt (998 / 1e5) ∧ 0.915e-3 * Real.sqrt (998 / 1e5) < 92e-6 := by
  have h1 : (0.0998:ℝ) < Real.sqrt (998 / 1e5) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt (998 / 1e5) < (0.1:ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> nlinarith

end WikiPhysics.BubblePhysics
