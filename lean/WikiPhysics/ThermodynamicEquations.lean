import WikiPhysics.Basic

/-!
# Thermodynamic equations — the acoustic gas constant, and the general identities

* Experimental axiom: R from the zero-pressure speed of sound in argon at the triple point of water
  (Moldover, Trusler, Edwards, Mehl, Davis, J. Res. NBS 93, 85 (1988)): R = 8.314471 ± 0.000014 J/(mol K).
* Theory: the measurement reads R from c₀² = γRT/M with γ = C_p/C_V = 5/3 (monatomic ideal gas, from
  c² = (∂p/∂ρ)_S and Mayer's C_p − C_V = R). The SI value N_A k_B = 8.314462618 lies inside the bar.
* Excluded: reading the same data with Newton's isothermal sound (γ = 1) or a diatomic γ = 7/5.
* Identities: Mayer's relation for an ideal gas from C_p − C_V = TVα²/β_T; γ = 5/3; Gibbs–Duhem from Euler;
  worked numbers for water and for the Clapeyron slope of boiling water.
-/

namespace WikiPhysics.ThermodynamicEquations

/-- Moldover et al. 1988: R = 8.314471(14). -/
axiom R_acoustic : ℝ
axiom R_acoustic_measured : (pm 8.314471 0.000014).mem R_acoustic

theorem R_SI_within_error_bar : (pm 8.314471 0.000014).mem R := by
  unfold R kB NA; constructor <;> norm_num

theorem newton_isothermal_excluded : ¬ (pm 8.314471 0.000014).mem (8.314471 * (5 / 3) / 1) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem diatomic_gamma_excluded : ¬ (pm 8.314471 0.000014).mem (8.314471 * (5 / 3) / (7 / 5)) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem monatomic_gamma (R : ℝ) (hR : R ≠ 0) : (5 / 2 * R) / (3 / 2 * R) = 5 / 3 := by
  field_simp; ring

/-- Ideal gas: α = 1/T, β_T = 1/p, V = nRT/p ⇒ T V α²/β_T = nR (Mayer's relation). -/
theorem mayer (n R T p : ℝ) (hT : T ≠ 0) (hp : p ≠ 0) :
    T * (n * R * T / p) * (1 / T) ^ 2 / (1 / p) = n * R := by
  field_simp

/-- Euler U = TS − pV + μN, differentiated, minus the fundamental relation dU = T dS − p dV + μ dN,
leaves the Gibbs–Duhem relation S dT − V dp + N dμ = 0. -/
theorem gibbs_duhem (T S p V μ N dT dS dp dV dμ dN : ℝ) :
    (T * dS + S * dT - p * dV - V * dp + μ * dN + N * dμ) - (T * dS - p * dV + μ * dN)
      = S * dT - V * dp + N * dμ := by ring

theorem water_cp_minus_cv : 43.74 < 298.15 * (1 / 997.0476) * (2.572889e-4 : ℝ) ^ 2 / 4.524617e-10 ∧
    298.15 * (1 / 997.0476) * (2.572889e-4 : ℝ) ^ 2 / 4.524617e-10 < 43.76 := by
  constructor <;> norm_num

theorem clapeyron_boiling : 3616 < (2.25647e6 : ℝ) / (373.124 * (1.673218 - 0.00104344)) ∧
    (2.25647e6 : ℝ) / (373.124 * (1.673218 - 0.00104344)) < 3617 := by
  constructor <;> norm_num

theorem sound_air : 331.3 < Real.sqrt (1.4 * R * 273.15 / 0.0289647) ∧ Real.sqrt (1.4 * R * 273.15 / 0.0289647) < 331.33 := by
  unfold R kB NA; constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

end WikiPhysics.ThermodynamicEquations
