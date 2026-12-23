import WikiPhysics.Basic

/-!
# Advection — upwind stability, numerical diffusion, ocean heat transport

* Experimental axiom: Atlantic meridional heat transport at 26.5° N from the RAPID array
  (Johns et al., J. Climate 24, 2429 (2011)): 1.33 ± 0.40 PW (mean ± standard deviation).
* Consistency check (weak): the advective estimate Q = ρ c_p Ψ ΔT with ρ = 1025 kg/m³,
  c_p = 3990 J/(kg K), overturning Ψ = 18.7 Sv and an assumed effective temperature
  difference ΔT = 17 K between the northward upper limb and the southward deep return
  gives 1.30 PW, inside the bar. ΔT is a chosen round number, so this only shows the order
  of magnitude is right.
* Excluded: no overturning (Ψ = 0) gives 0 PW, outside the bar; ΔT = 30 K would give 2.3 PW,
  also outside.
* Theory (algebra): for the first-order upwind scheme with Courant number C and phase θ,
  |g|² = (1 − C + C cos θ)² + (C sin θ)² = 1 − 2C(1 − C)(1 − cos θ), and |g|² ≤ 1 when
  0 ≤ C ≤ 1. Numerical diffusion u Δx (1 − C)/2; for u = 1, Δx = 0.05, C = 0.5 it is 0.0125,
  and the pulse peak after t = 5 drops to √(0.045/0.17) ≈ 0.514.
-/

namespace WikiPhysics.Advection

def rapidMHT : Bar := ⟨1.33e15 - 0.40e15, 1.33e15 + 0.40e15⟩

axiom heatTransport : ℝ
axiom rapid_measured : rapidMHT.mem heatTransport

theorem advective_estimate_within_error_bar : rapidMHT.mem (1025 * 3990 * 18.7e6 * 17) := by
  show (1.33e15 - 0.40e15 : ℝ) ≤ 1025 * 3990 * 18.7e6 * 17 ∧
    (1025 * 3990 * 18.7e6 * 17 : ℝ) ≤ 1.33e15 + 0.40e15
  constructor <;> norm_num

theorem no_overturning_excluded : ¬ rapidMHT.mem (1025 * 3990 * 0 * 17) := by
  rintro ⟨h, _⟩
  have h' : (1.33e15 - 0.40e15 : ℝ) ≤ 1025 * 3990 * 0 * 17 := h
  norm_num at h'

theorem large_dT_excluded : ¬ rapidMHT.mem (1025 * 3990 * 18.7e6 * 30) := by
  rintro ⟨_, h⟩
  have h' : (1025 * 3990 * 18.7e6 * 30 : ℝ) ≤ 1.33e15 + 0.40e15 := h
  norm_num at h'

/-- Amplification factor of the upwind scheme (s² = 1 − c²). -/
theorem upwind_amplification (C c s : ℝ) (hs : s ^ 2 = 1 - c ^ 2) :
    (1 - C + C * c) ^ 2 + (C * s) ^ 2 = 1 - 2 * C * (1 - C) * (1 - c) := by
  have : (C * s) ^ 2 = C ^ 2 * (1 - c ^ 2) := by rw [mul_pow, hs]
  rw [this]; ring

theorem upwind_stable (C c : ℝ) (hC0 : 0 ≤ C) (hC1 : C ≤ 1) (hc : c ≤ 1) :
    1 - 2 * C * (1 - C) * (1 - c) ≤ 1 := by
  have : 0 ≤ C * (1 - C) := mul_nonneg hC0 (by linarith)
  have : 0 ≤ C * (1 - C) * (1 - c) := mul_nonneg this (by linarith)
  linarith

theorem upwind_unstable_example : 1 < 1 - 2 * (1.5 : ℝ) * (1 - 1.5) * (1 - (-1)) := by norm_num

theorem numerical_diffusion : (1 : ℝ) * 0.05 * (1 - 0.5) / 2 = 0.0125 := by norm_num

theorem peak_drop :
    (0.514 : ℝ) ^ 2 ≤ 0.045 / (0.045 + 2 * 0.0125 * 5) ∧
    (0.045 / (0.045 + 2 * 0.0125 * 5) : ℝ) ≤ 0.515 ^ 2 := by
  constructor <;> norm_num

/-- Thermal advection: 10 m/s across 5 K per 500 km is 8.64 K per day. -/
theorem thermal_advection : (10 : ℝ) * (5 / 500e3) * 86400 = 8.64 := by norm_num

/-- CFL limit for Δx = 1 km, u = 10 m/s. -/
theorem cfl_limit : (1000 : ℝ) / 10 = 100 := by norm_num

end WikiPhysics.Advection
