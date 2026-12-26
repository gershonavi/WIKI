import Mathlib

/-!
# Friedmann's vorticity equation (compressible fluid)

Checked:
* the quotient-rule step: with Dω = S - ω·div + B/ρ² and Dρ = -ρ·div,
  Dω/ρ - ω Dρ/ρ² = S/ρ + B/ρ³ (component-wise, scalars);
* barotropic case: ∇ρ × (c ∇ρ) = 0, so the baroclinic term vanishes;
* sea-breeze numbers: g ΔT/(T Δx) ≈ 8.46e-6 s^-2 and Bjerknes dΓ/dt = R ΔT ln(10/9) ≈ 151 m²/s².

No experimental axiom: the example is an illustrative estimate.
-/

namespace WikiPhysics.FriedmannVorticity

noncomputable section

/-- quotient rule step, the expansion terms cancel -/
theorem quotient_step (ω S B divv ρ : ℝ) (hρ : ρ ≠ 0) :
    (S - ω * divv + B / ρ ^ 2) / ρ - ω * (-ρ * divv) / ρ ^ 2 = S / ρ + B / ρ ^ 3 := by
  first | (field_simp; ring) | field_simp

/-- barotropic fluid: ∇p parallel to ∇ρ makes the baroclinic term vanish -/
theorem barotropic_cross (g : Fin 3 → ℝ) (c : ℝ) : crossProduct g (c • g) = 0 := by
  first | simp [cross_self] | (rw [LinearMap.map_smul, cross_self, smul_zero])

/-- baroclinic generation rate for ΔT = 5 K over 20 km at 290 K -/
theorem generation_rate : 8.45e-6 < (9.81 : ℝ) / 290 * (5 / 20000) ∧ (9.81 : ℝ) / 290 * (5 / 20000) < 8.47e-6 := by
  constructor <;> norm_num

/-- vorticity after one hour without friction, ≈ 0.030 s^-1 -/
theorem vorticity_one_hour : 0.030 < (9.81 : ℝ) / 290 * (5 / 20000) * 3600 ∧ (9.81 : ℝ) / 290 * (5 / 20000) * 3600 < 0.031 := by
  constructor <;> norm_num

/-- coarse log bounds: 1 - 9/10 ≤ ln(10/9) ≤ 10/9 - 1 -/
theorem log_bounds : 0.1 ≤ Real.log (10 / 9) ∧ Real.log (10 / 9) ≤ 1 / 9 := by
  constructor
  · have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 10 / 9 by norm_num)
    norm_num at this ⊢; linarith
  · have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 / 9 by norm_num)
    norm_num at this ⊢; linarith

/-- Bjerknes: dΓ/dt = 287 · 5 · ln(10/9) lies between 143.5 and 159.5 m²/s²
(the article's 151 uses ln(10/9) = 0.1054, checked here only through these coarse bounds
and the decimal product below) -/
theorem bjerknes_rate : 143.5 ≤ 287 * 5 * Real.log (10 / 9) ∧ 287 * 5 * Real.log (10 / 9) ≤ 159.5 := by
  obtain ⟨h1, h2⟩ := log_bounds
  constructor <;> nlinarith

theorem bjerknes_decimal : (287 : ℝ) * 5 * 0.1054 = 151.249 := by norm_num

/-- mean wind acceleration along a 41.8 km loop, ≈ 3.6e-3 m/s² -/
theorem acceleration : 3.6e-3 < (151.249 : ℝ) / 41800 ∧ (151.249 : ℝ) / 41800 < 3.7e-3 := by
  constructor <;> norm_num

end

end WikiPhysics.FriedmannVorticity
