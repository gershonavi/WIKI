import WikiPhysics.Basic

/-!
# List of physics awards — the solar constant (Henry Draper Medal, first awarded to Langley, 1886)

* Experimental axiom: total solar irradiance at 1 AU during the 2008 solar minimum,
  TSI = 1360.8 ± 0.5 W/m² (Kopp & Lean, Geophys. Res. Lett. 38, L01706, 2011; SORCE/TIM).
* Within (consistency): σ T⁴ (R☉/AU)² with the IAU 2015 nominal solar values T_eff = 5772 K and
  R☉ = 6.957 × 10⁸ m, and AU = 1.495978707 × 10¹¹ m, gives 1361.2 W/m².
  **Honesty note:** the IAU nominal T_eff was itself derived from a TSI of 1361 W/m², so this is a
  consistency check of the Stefan–Boltzmann chain, not an independent test.
* Excluded: Langley's 1884 Mount Whitney value, 3.07 cal cm⁻² min⁻¹ ≈ 2142 W/m²; Pouillet's 1838
  value, 1.7633 cal cm⁻² min⁻¹ ≈ 1230 W/m²; and the ASTM E-490 (2000) standard, 1366.1 W/m², which
  reflected the radiometer scale used before TIM (Kopp & Lean traced the ~5 W/m² offset to
  scattered light in the older instruments).
-/

namespace WikiPhysics.ListOfPhysicsAwards

axiom tsi : ℝ
axiom kopp_lean_2011 : (pm 1360.8 0.5).mem tsi

/-- Solar irradiance at 1 AU from the Stefan–Boltzmann law, in W/m². -/
def fromStefanBoltzmann : ℚ := 5.670374419e-8 * 5772 ^ 4 * (6.957e8 / 1.495978707e11) ^ 2

theorem stefan_boltzmann_within_error_bar : (pm 1360.8 0.5).mem ((fromStefanBoltzmann : ℚ) : ℝ) := by
  have h1 : (1360.3 : ℚ) ≤ fromStefanBoltzmann := by unfold fromStefanBoltzmann; norm_num
  have h2 : fromStefanBoltzmann ≤ (1361.3 : ℚ) := by unfold fromStefanBoltzmann; norm_num
  constructor
  · change (1360.8 : ℝ) - 0.5 ≤ _
    have := (Rat.cast_le (K := ℝ)).mpr h1; push_cast at this ⊢; linarith
  · change _ ≤ (1360.8 : ℝ) + 0.5
    have := (Rat.cast_le (K := ℝ)).mpr h2; push_cast at this ⊢; linarith

/-- 1 cal/(cm² min) = 4.1868 J / (10⁻⁴ m² × 60 s) = 697.8 W/m². -/
def calPerCm2Min : ℚ := 4.1868 / (1e-4 * 60)

theorem langley_excluded : ¬ (pm 1360.8 0.5).mem (((3.07 * calPerCm2Min : ℚ)) : ℝ) := by
  have h : (2000 : ℚ) < 3.07 * calPerCm2Min := by unfold calPerCm2Min; norm_num
  rintro ⟨_, h2⟩
  change _ ≤ (1360.8 : ℝ) + 0.5 at h2
  have := (Rat.cast_lt (K := ℝ)).mpr h; push_cast at this h2; linarith

theorem pouillet_excluded : ¬ (pm 1360.8 0.5).mem (((1.7633 * calPerCm2Min : ℚ)) : ℝ) := by
  have h : 1.7633 * calPerCm2Min < (1300 : ℚ) := by unfold calPerCm2Min; norm_num
  rintro ⟨h1, _⟩
  change (1360.8 : ℝ) - 0.5 ≤ _ at h1
  have := (Rat.cast_lt (K := ℝ)).mpr h; push_cast at this h1; linarith

theorem astm_e490_excluded : ¬ (pm 1360.8 0.5).mem (1366.1 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

/-- Earth's mean insolation is a quarter of the TSI (sphere area 4πR² versus disc πR²):
between 340.07 and 340.33 W/m² for any value in the bar. -/
theorem mean_insolation : (340.07 : ℝ) ≤ tsi / 4 ∧ tsi / 4 ≤ 340.33 := by
  obtain ⟨h1, h2⟩ := kopp_lean_2011
  change (1360.8 : ℝ) - 0.5 ≤ tsi at h1
  change tsi ≤ (1360.8 : ℝ) + 0.5 at h2
  constructor <;> linarith

end WikiPhysics.ListOfPhysicsAwards
