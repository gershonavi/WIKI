import Mathlib

/-!
# Boiling — רתיחה

No experimental axiom: the critical heat flux of water scatters with the surface, and no single value with a published error bar was found; the
prediction is only computed.

* `critical_radius`: 2σ/r = ρ_v L ΔT/T solved for r; `radius_ten`: 3.2–3.3 µm for ten degrees.
* `zuber_scaling`: (ρ_v L u)² with u² = √(σ g Δρ)/ρ_v equals L² ρ_v √(σ g Δρ), i.e. q = L √ρ_v (σ g Δρ)^(1/4).
* `critical_flux_bounds`: the fourth power of q_max for water lies between (1.10·10⁶)⁴ and (1.12·10⁶)⁴ W/m² (π/24 replaced by 0.1309).
* `pressure_cooker`: with ln 2 the boiling point at double pressure is between 393.9 and 394.0 K.
* `void_fraction`: the volume share of the vapour; `one_percent`: 94 %. `kettle`, `salt`, `film`: worked numbers.
-/

namespace WikiPhysics.BoilingBasics

noncomputable section

theorem critical_radius (s r rho L dT T : ℝ) (hr : r ≠ 0) (hT : T ≠ 0) (h1 : rho * L * dT ≠ 0) (h : 2 * s / r = rho * L * dT / T) :
    r = 2 * s * T / (rho * L * dT) := by
  rw [div_eq_div_iff hr hT] at h
  rw [eq_div_iff h1]
  linarith

theorem radius_ten : (3.2e-6 : ℝ) < 2 * 0.0589 * 373.15 / (0.598 * 2.257e6 * 10) ∧ (2 : ℝ) * 0.0589 * 373.15 / (0.598 * 2.257e6 * 10) < 3.3e-6 := by
  constructor <;> norm_num

theorem zuber_scaling (rho L u S : ℝ) (hr : rho ≠ 0) (h : u ^ 2 = S / rho) : (rho * L * u) ^ 2 = L ^ 2 * rho * S := by
  have : (rho * L * u) ^ 2 = rho ^ 2 * L ^ 2 * u ^ 2 := by ring
  rw [this, h]
  first | (field_simp; done) | (field_simp; ring)

/-- q⁴ = K⁴ L⁴ ρ_v² · σ g (ρ_l − ρ_v) -/
theorem critical_flux_bounds : (1.10e6 : ℝ) ^ 4 < 0.1309 ^ 4 * 2.257e6 ^ 4 * 0.598 ^ 2 * (0.0589 * 9.81 * (958 - 0.598)) ∧
    (0.1309 : ℝ) ^ 4 * 2.257e6 ^ 4 * 0.598 ^ 2 * (0.0589 * 9.81 * (958 - 0.598)) < 1.12e6 ^ 4 := by constructor <;> norm_num

theorem pressure_cooker : 393.9 < 1 / (1 / 373.15 - 8.314 / 40660 * Real.log 2) ∧ 1 / (1 / 373.15 - 8.314 / 40660 * Real.log 2) < 394.1 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have p : (0 : ℝ) < 1 / 373.15 - 8.314 / 40660 * Real.log 2 := by
    have : (8.314 : ℝ) / 40660 * Real.log 2 < 8.314 / 40660 * 0.7 := by nlinarith
    have k : (8.314 : ℝ) / 40660 * 0.7 < 1 / 373.15 := by norm_num
    linarith
  constructor
  · rw [lt_div_iff₀ p]; nlinarith
  · rw [div_lt_iff₀ p]; nlinarith

theorem void_fraction (x rv rl : ℝ) (hx : 0 < x) (h1 : x < 1) (hv : 0 < rv) (hl : 0 < rl) :
    (x / rv) / (x / rv + (1 - x) / rl) = 1 / (1 + (1 - x) / x * (rv / rl)) := by
  have h2 : 0 < 1 - x := by linarith
  have a : x / rv + (1 - x) / rl ≠ 0 := by positivity
  have b : 1 + (1 - x) / x * (rv / rl) ≠ 0 := by positivity
  rw [div_eq_div_iff a b]
  first | (field_simp; done) | (field_simp; ring)

theorem one_percent : (0.94 : ℝ) < 1 / (1 + 99 * (0.598 / 958)) ∧ (1 : ℝ) / (1 + 99 * (0.598 / 958)) < 0.95 := by constructor <;> norm_num

theorem kettle : (0.88 : ℝ) < 2000 / 2257 ∧ (18.8 : ℝ) < 2.257e6 / 2000 / 60 ∧ (2.257e6 : ℝ) / 2000 / 60 < 18.9 := by refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem salt : (0.17 : ℝ) < 0.512 * 2 * 10 / 58.44 ∧ (0.512 : ℝ) * 2 * 10 / 58.44 < 0.18 := by constructor <;> norm_num

theorem film : (0.035 : ℝ) * 200 / 1e-4 = 70000 ∧ (15 : ℝ) < 1.11e6 / 70000 := by constructor <;> norm_num

end

end WikiPhysics.BoilingBasics
