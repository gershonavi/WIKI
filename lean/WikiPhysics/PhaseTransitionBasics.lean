import Mathlib

/-!
# Phase transition — מעבר פאזה

* `clausius_clapeyron`: V₁dp − S₁dT = V₂dp − S₂dT with S₂ − S₁ = L/T gives dp/dT = L/(TΔV).
* `landau_minimum`, `landau_energy`, `landau_order`: below T_c the minimum of a(T−T_c)m² + bm⁴ is at m² = a(T_c−T)/(2b), with the value −a²(T_c−T)²/(4b),
  and no m gives less. `first_order`: at t = b²/(4c), m² = b/(2c) both F and F' vanish.
* `nucleus`: the critical radius r* = 2γ/g is stationary and the barrier is (4π/3)γr*².
* `water_entropy`, `kettle`, `skater`, `radius`, `rushbrooke`: worked numbers.
* `helium_disagreement`: PUBLISHED values: experiment α = −0.0127 ± 0.0003 (Lipa et al. 2003) and Monte Carlo ν = 0.67169 ± 0.00007 (Hasenbusch 2019),
  α = 2 − 3ν. The two intervals exclude each other. The bars are used as hard intervals of ONE standard deviation;
  `helium_disagreement_3sigma` repeats the statement with three.
-/

namespace WikiPhysics.PhaseTransitionBasics

noncomputable section

theorem clausius_clapeyron (V1 V2 S1 S2 T L dp dT : ℝ) (hT : T ≠ 0) (hV : V2 - V1 ≠ 0) (hdT : dT ≠ 0)
    (h : V1 * dp - S1 * dT = V2 * dp - S2 * dT) (hS : S2 - S1 = L / T) : dp / dT = L / (T * (V2 - V1)) := by
  have h1 : (V2 - V1) * dp = (S2 - S1) * dT := by linarith
  rw [hS] at h1
  have h2 : T * ((V2 - V1) * dp) = L * dT := by rw [h1]; field_simp
  rw [div_eq_div_iff hdT (mul_ne_zero hT hV)]
  linarith

def F (a b τ m : ℝ) : ℝ := -(a * τ) * m ^ 2 + b * m ^ 4

/-- τ = T_c − T > 0; the square of the order parameter at the minimum is aτ/(2b) -/
theorem landau_energy (a b τ m : ℝ) (hb : b ≠ 0) (hm : m ^ 2 = a * τ / (2 * b)) : F a b τ m = -(a * τ) ^ 2 / (4 * b) := by
  unfold F
  have h : m ^ 4 = (m ^ 2) ^ 2 := by ring
  rw [h, hm]
  first | (field_simp; done) | (field_simp; ring)

theorem landau_minimum (a b τ m : ℝ) (hb : 0 < b) : -(a * τ) ^ 2 / (4 * b) ≤ F a b τ m := by
  unfold F
  rw [div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg (2 * b * m ^ 2 - a * τ)]

theorem landau_order (a b τ m : ℝ) (hb : b ≠ 0) (hm : m ^ 2 = a * τ / (2 * b)) : -2 * (a * τ) * m + 4 * b * m ^ 3 = 0 := by
  have h : -2 * (a * τ) * m + 4 * b * m ^ 3 = m * (4 * b * m ^ 2 - 2 * (a * τ)) := by ring
  rw [h, hm]
  have h2 : 4 * b * (a * τ / (2 * b)) - 2 * (a * τ) = 0 := by
    first | (field_simp; done) | (field_simp; ring)
  rw [h2, mul_zero]

/-- with x = m²: F = t x − b x² + c x³ vanishes together with its slope -/
theorem first_order (b c : ℝ) (hc : c ≠ 0) :
    b ^ 2 / (4 * c) * (b / (2 * c)) - b * (b / (2 * c)) ^ 2 + c * (b / (2 * c)) ^ 3 = 0 ∧
      b ^ 2 / (4 * c) - 2 * b * (b / (2 * c)) + 3 * c * (b / (2 * c)) ^ 2 = 0 := by
  constructor
  · first | (field_simp; done) | (field_simp; ring) | (field_simp; norm_num)
  · first | (field_simp; done) | (field_simp; ring) | (field_simp; norm_num)

theorem nucleus (γ g : ℝ) (hg : g ≠ 0) :
    8 * Real.pi * (2 * γ / g) * γ - 4 * Real.pi * (2 * γ / g) ^ 2 * g = 0 ∧
      4 * Real.pi * (2 * γ / g) ^ 2 * γ - 4 / 3 * Real.pi * (2 * γ / g) ^ 3 * g = 4 * Real.pi / 3 * γ * (2 * γ / g) ^ 2 := by
  constructor
  · first | (field_simp; done) | (field_simp; ring)
  · first | (field_simp; done) | (field_simp; ring)

theorem water_entropy : (21.9 : ℝ) < 6010 / 273.15 ∧ (6010 : ℝ) / 273.15 < 22.1 ∧ (108 : ℝ) < 40660 / 373.15 ∧ (40660 : ℝ) / 373.15 < 109 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem kettle : (167 : ℝ) < 4186 * 80 / 2000 ∧ (4186 : ℝ) * 80 / 2000 < 168 ∧ (1128 : ℝ) < 2.257e6 / 2000 ∧ (2.257e6 : ℝ) / 2000 < 1129 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- melting point shift for the skater, in degrees (volumes from the densities 999.84 and 916.7 kg/m³) -/
theorem skater : (0.145 : ℝ) < 60 * 9.81 / 3e-4 * (273.15 * (1 / 916.7 - 1 / 999.84) / 333.55e3) ∧
    (60 : ℝ) * 9.81 / 3e-4 * (273.15 * (1 / 916.7 - 1 / 999.84) / 333.55e3) < 0.147 := by constructor <;> norm_num

theorem radius : (5.8e-8 : ℝ) < 2 * 0.033 * 273.15 / (333.55e3 * 916.7 * 1) ∧ (2 : ℝ) * 0.033 * 273.15 / (333.55e3 * 916.7 * 1) < 5.9e-8 := by
  constructor <;> norm_num

theorem rushbrooke : |(0.110 : ℝ) + 2 * 0.326 + 1.237 - 2| < 0.002 ∧ (0 : ℝ) + 2 * 0.125 + 1.75 = 2 := by
  constructor
  · rw [abs_lt]; constructor <;> norm_num
  · norm_num

axiom alphaOrbit : ℝ
axiom alphaOrbit_bar : |alphaOrbit - (-0.0127)| ≤ 0.0003
axiom nuMonteCarlo : ℝ
axiom nuMonteCarlo_bar : |nuMonteCarlo - 0.67169| ≤ 0.00007

theorem helium_disagreement : 0.0018 < alphaOrbit - (2 - 3 * nuMonteCarlo) := by
  have h := abs_le.mp alphaOrbit_bar
  have k := abs_le.mp nuMonteCarlo_bar
  linarith [h.1, k.1]

theorem helium_disagreement_3sigma (x y : ℝ) (hx : |x - (-0.0127)| ≤ 3 * 0.0003) (hy : |y - 0.67169| ≤ 3 * 0.00007) :
    0 < x - (2 - 3 * y) := by
  have h := abs_le.mp hx
  have k := abs_le.mp hy
  linarith [h.1, k.1]

end

end WikiPhysics.PhaseTransitionBasics
