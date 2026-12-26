import Mathlib

/-!
# Gyroturbulent instability: energy exchange and a toy feedback model

Checked:
* the Coriolis force does no work on the mean flow except through the turbulent part:
  U · (-2ρ̄ Ω×U - 2 Ω×S) = -2 U · (Ω×S);
* toy model (built for illustration, not taken from the literature):
  dU/dt = F - βk, dk/dt = k(βU - 1/τ); equilibrium k* = F/β, U* = 1/(βτ);
  H = (U - U*)²/2 + k - k* ln k is conserved (its time derivative vanishes);
  the linearised frequency is √(βF);
* numbers: the order-of-magnitude atmospheric estimate and the 40-day toy period.

No experimental axiom: the parameters of the toy model were chosen to give
a period of the order of the index cycle, so this is not a test of the mechanism.
-/

namespace WikiPhysics.GyroturbulentInstability

open Matrix

noncomputable section

/-- work of the mean Coriolis force on the mean flow -/
theorem mean_work (U Ω S : Fin 3 → ℝ) (ρ : ℝ) :
    U ⬝ᵥ (-(2 * ρ) • crossProduct Ω U - (2 : ℝ) • crossProduct Ω S)
      = -2 * (U ⬝ᵥ crossProduct Ω S) := by
  rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, dot_cross_self]
  simp
  ring

/-- the total Coriolis work vanishes, so the turbulence receives +2 U·(Ω×S) -/
theorem total_work (v Ω : Fin 3 → ℝ) : v ⬝ᵥ crossProduct Ω v = 0 := dot_cross_self Ω v

/-- the conserved quantity: dH/dt = (U-U*)·β(k*-k) + (1 - k*/k)·βk(U-U*) = 0 -/
theorem H_conserved (U Us k ks β : ℝ) (hk : k ≠ 0) :
    (U - Us) * (β * (ks - k)) + (1 - ks / k) * (β * k * (U - Us)) = 0 := by
  first | (field_simp; ring) | field_simp

/-- the toy-model right-hand sides vanish at the equilibrium -/
theorem equilibrium (F β τ : ℝ) (hβ : β ≠ 0) (hτ : τ ≠ 0) :
    F - β * (F / β) = 0 ∧ (F / β) * (β * (1 / (β * τ)) - 1 / τ) = 0 := by
  constructor
  · first | (field_simp; ring) | field_simp
  · first | (field_simp; ring) | field_simp | (rw [show β * (1 / (β * τ)) = 1 / τ by field_simp]; ring)

/-- linearisation: U'' = -β F U' (with k'' eliminated) -/
theorem linearised (β F Up kp : ℝ) :
    let dU := -β * kp
    let dk := F * Up
    -β * dk = -(β * F) * Up := by
  intro dU dk; ring

/-- numbers of the toy model: k* ≈ 30.3, U* ≈ 7.0 m/s -/
theorem toy_numbers : 30.3 < (1e-5 : ℝ) / 3.3e-7 ∧ (1e-5 : ℝ) / 3.3e-7 < 30.31 ∧
    7.01 < 1 / ((3.3e-7 : ℝ) * 432000) ∧ 1 / ((3.3e-7 : ℝ) * 432000) < 7.02 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- period 2π/√(βF) is between 39.9 and 40.2 days -/
theorem toy_period :
    39.9 < 2 * Real.pi / Real.sqrt (3.3e-7 * 1e-5) / 86400 ∧
    2 * Real.pi / Real.sqrt (3.3e-7 * 1e-5) / 86400 < 40.2 := by
  have hp1 := Real.pi_gt_d4
  have hp2 := Real.pi_lt_d4
  have s1 : (1.8165e-6 : ℝ) < Real.sqrt (3.3e-7 * 1e-5) := by
    rw [show (1.8165e-6 : ℝ) = Real.sqrt ((1.8165e-6) ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have s2 : Real.sqrt (3.3e-7 * 1e-5) < 1.8167e-6 := by
    rw [show (1.8167e-6 : ℝ) = Real.sqrt ((1.8167e-6) ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs : 0 < Real.sqrt (3.3e-7 * 1e-5) := by linarith
  rw [div_div]
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-- atmospheric estimate: 2Ω S/ρ ≈ 4.2e-8 m/s² for S = 3.43e-4 kg/(m² s) -/
theorem coriolis_estimate : 4.1e-8 < 2 * (7.292e-5 : ℝ) * 3.43e-4 / 1.2 ∧
    2 * (7.292e-5 : ℝ) * 3.43e-4 / 1.2 < 4.2e-8 := by
  constructor <;> norm_num

end

end WikiPhysics.GyroturbulentInstability
