import WikiPhysics.Basic

/-!
# Dilution factor of radiation (מקדם הדילול (קרינה))

* **Experimental axiom (our bar).** The total solar irradiance at 1 au,
  S = 1361 W/m², with a bar ±1 W/m² that is **ours** (it covers the SORCE/TSIS values
  1360.8–1361.6 W/m²).
* **Theory.** In the far field the flux of a diluted black body is
  `F = c u = 4 W σ T⁴ = (R/r)² σ T⁴`. With the IAU 2015 nominal solar radius
  6.957 × 10⁸ m, T_eff = 5772 K and 1 au = 1.495978707 × 10¹¹ m it gives 1361.2 W/m², and
  `solar_flux_within_error_bar` proves it lies in the bar. **Caveat:** the nominal
  T_eff = 5772 K was itself derived from the measured irradiance, so this is a consistency
  check of the dilution formula, not an independent prediction.
* **Algebra.** The exact factor `W = (1 − √(1 − x²))/2` (x = R/r) is at least the far-field
  value `x²/4`; at the stellar surface W = 1/2; and in diluted radiation the level ratio
  from radiative balance is `n₂/n₁ = W/(eˣ − 1 + W)` (equal statistical weights, E = eˣ).
-/

namespace WikiPhysics.RadiationDilutionFactor

axiom S_sun : ℝ
axiom S_sun_bar : (pm 1361 1).mem S_sun

/-- Stefan–Boltzmann constant (value of the exact CODATA expression, rounded). -/
def sigmaSB : ℝ := 5.670374419e-8

noncomputable def solar_flux : ℝ := (6.957e8 / 1.495978707e11) ^ 2 * sigmaSB * 5772 ^ 4

theorem solar_flux_within_error_bar : (pm 1361 1).mem solar_flux := by
  unfold solar_flux sigmaSB
  refine ⟨?_, ?_⟩
  · show (1361:ℝ) - 1 ≤ _
    norm_num
  · show _ ≤ (1361:ℝ) + 1
    norm_num

theorem surface_value : (1 - Real.sqrt (1 - 1 ^ 2)) / 2 = (1 / 2 : ℝ) := by
  norm_num

theorem far_field_lower (x : ℝ) (hx : x ^ 2 ≤ 1) : x ^ 2 / 4 ≤ (1 - Real.sqrt (1 - x ^ 2)) / 2 := by
  have hnn : 0 ≤ 1 - x ^ 2 / 2 := by nlinarith
  have hle : 1 - x ^ 2 ≤ (1 - x ^ 2 / 2) ^ 2 := by nlinarith [sq_nonneg (x ^ 2)]
  have hs : Real.sqrt (1 - x ^ 2) ≤ 1 - x ^ 2 / 2 := by
    calc Real.sqrt (1 - x ^ 2) ≤ Real.sqrt ((1 - x ^ 2 / 2) ^ 2) := Real.sqrt_le_sqrt hle
      _ = 1 - x ^ 2 / 2 := Real.sqrt_sq hnn
  linarith

theorem level_ratio (n1 n2 W E K B : ℝ) (hK : K ≠ 0) (hB : B ≠ 0) (hE : E - 1 ≠ 0)
    (hden : E - 1 + W ≠ 0) (hn1 : n1 ≠ 0)
    (hbal : n1 * B * (W * K / (E - 1)) = n2 * (K * B + B * (W * K / (E - 1)))) :
    n2 / n1 = W / (E - 1 + W) := by
  rw [div_eq_div_iff hn1 hden]
  have hq : W * K / (E - 1) * (E - 1) = W * K := div_mul_cancel₀ _ hE
  have hKB : K * B ≠ 0 := mul_ne_zero hK hB
  have hT : (n2 * (E - 1 + W) - W * n1) * (K * B) = 0 := by
    linear_combination -(E - 1) * hbal + (n1 * B - n2 * B) * hq
  rcases mul_eq_zero.mp hT with h | h
  · linarith
  · exact absurd h hKB

end WikiPhysics.RadiationDilutionFactor
