import WikiPhysics.Basic

/-!
# Compressibility — דחיסות

Checks of the derivations and worked numbers in the article:
* `ideal_isothermal`: for `V(p) = a/p` (a = nRT), `dV/dp = -a/p²` and `κ_T = -(1/V) dV/dp = 1/p`;
* `ideal_adiabatic`: for `V(p) = K p^(-1/γ)` written as `dV/dp = -V/(γ p)`, `κ_S = 1/(γ p)`;
* `ks_from_kt`: from `κ_S = κ_T - T V α²/C_p` and `C_p - C_V = T V α²/κ_T` follows `κ_S = κ_T C_V/C_p`;
* `vdw_slope_at_critical_isochore`: in reduced units `∂p/∂V = -24T/(3V-1)² + 6/V³` equals `-6(T-1)` at `V = 1`
  (the derivative formula itself is the textbook one; only its value at V = 1 is checked);
* `vdw_co2`: `1/(6·0.01)/7.38e6 ∈ (2.25, 2.27)·10⁻⁶ Pa⁻¹`;
* `air_1atm`: `1/101325 ∈ (9.86, 9.87)·10⁻⁶` and `1/(1.4·101325) ∈ (7.04, 7.06)·10⁻⁶`;
* `ocean`: `4.6e-10 × 1.1e8 = 0.0506`;
* `water_ks`: `κ_T - Tα²/(ρ c_p)` with the article's inputs lies in (4.477, 4.479)·10⁻¹⁰;
* `fluct_air`: `N = pV/(k_B T)` for 1 µm³ at 1 atm, 300 K lies in (2.44, 2.45)·10⁷;
* `water_structure_factor`: `ρ R T κ_T / M ∈ (0.0620, 0.0622)`;
* `air_sound`: `γ R T / M ∈ (343², 343.5²)`;
* `n2_virial`: `(b - a/(RT))·p/(RT) ∈ (-6.7, -6.5)·10⁻⁴`.

**Experimental axiom (our bar).** The speed of sound in pure water at 25 °C,
`c_w ∈ [1496.5, 1496.9]` m/s (around the commonly quoted 1496.7 m/s; the bar is ours).
`sound_water_within_error_bar`: `c = 1/√(ρ κ_S)` with ρ = 997.05 kg/m³ and κ_S = 4.4775·10⁻¹⁰ Pa⁻¹
lies in (1496, 1497.5), hence within 1 m/s of the measured value. The inputs ρ, κ_T, α, c_p are
handbook values quoted from memory, so this is a consistency check at the 0.1% level, not a prediction.
-/

namespace WikiPhysics.Compressibility

open Real

theorem ideal_isothermal (a p : ℝ) (ha : a ≠ 0) (hp : p ≠ 0) :
    HasDerivAt (fun q => a / q) (-a / p ^ 2) p ∧ -(1 / (a / p)) * (-a / p ^ 2) = 1 / p := by
  constructor
  · have h := (hasDerivAt_inv hp).const_mul a
    convert h using 1 <;> first | ring | (ext q; simp [div_eq_mul_inv])
  · first | (field_simp; ring) | field_simp

theorem ideal_adiabatic (V p γ : ℝ) (hV : V ≠ 0) (hp : p ≠ 0) (hg : γ ≠ 0) :
    -(1 / V) * (-V / (γ * p)) = 1 / (γ * p) := by
  first | (field_simp; ring) | field_simp

theorem ks_from_kt (kT kS Cp Cv X : ℝ) (hT : kT ≠ 0) (hC : Cp ≠ 0)
    (h1 : kS = kT - X / Cp) (h2 : Cp - Cv = X / kT) : kS = kT * Cv / Cp := by
  have hX : X = kT * (Cp - Cv) := by
    rw [h2]; first | (field_simp; ring) | field_simp
  rw [h1, hX]; first | (field_simp; ring) | field_simp

theorem vdw_slope_at_critical_isochore (T : ℝ) :
    -24 * T / (3 * (1 : ℝ) - 1) ^ 2 + 6 / (1 : ℝ) ^ 3 = -6 * (T - 1) := by
  first | ring | (norm_num; ring) | norm_num

theorem vdw_co2 : (2.25e-6 : ℝ) < 1 / (6 * 0.01) / 7.38e6 ∧ 1 / (6 * 0.01) / 7.38e6 < (2.27e-6 : ℝ) := by
  norm_num

theorem air_1atm : (9.86e-6 : ℝ) < 1 / 101325 ∧ 1 / (101325 : ℝ) < 9.87e-6 ∧
    (7.04e-6 : ℝ) < 1 / (1.4 * 101325) ∧ 1 / ((1.4 : ℝ) * 101325) < 7.06e-6 := by
  norm_num

theorem ocean : (4.6e-10 : ℝ) * 1.1e8 = 0.0506 := by norm_num

theorem water_ks : (4.477e-10 : ℝ) < 4.525e-10 - 298.15 * (2.57e-4) ^ 2 / (997.05 * 4181.3) ∧
    (4.525e-10 : ℝ) - 298.15 * (2.57e-4) ^ 2 / (997.05 * 4181.3) < 4.479e-10 := by
  norm_num

theorem fluct_air : (2.44e7 : ℝ) < 101325 * 1e-18 / (kB * 300) ∧ 101325 * 1e-18 / (kB * 300) < 2.45e7 := by
  unfold kB; norm_num

theorem water_structure_factor : (0.0620 : ℝ) < 997.05 * R * 298.15 * 4.525e-10 / 0.018015 ∧
    997.05 * R * 298.15 * 4.525e-10 / 0.018015 < (0.0622 : ℝ) := by
  unfold R kB NA; norm_num

theorem air_sound : (343 : ℝ) ^ 2 < 1.4 * R * 293.15 / 0.028965 ∧ 1.4 * R * 293.15 / 0.028965 < (343.5 : ℝ) ^ 2 := by
  unfold R kB NA; norm_num

theorem n2_virial : (-6.7e-4 : ℝ) < (3.87e-5 - 0.137 / (8.314 * 300)) * (101325 / (8.314 * 300)) ∧
    (3.87e-5 - 0.137 / (8.314 * 300)) * (101325 / ((8.314 : ℝ) * 300)) < -6.5e-4 := by
  norm_num

/-- the speed of sound from the adiabatic compressibility -/
noncomputable def cTheory : ℝ := 1 / Real.sqrt (997.05 * 4.4775e-10)

theorem cTheory_bounds : (1496 : ℝ) < cTheory ∧ cTheory < 1497.5 := by
  have hx : (0 : ℝ) < 997.05 * 4.4775e-10 := by norm_num
  have hs : 0 < Real.sqrt (997.05 * 4.4775e-10) := Real.sqrt_pos.mpr hx
  have lo : Real.sqrt (997.05 * 4.4775e-10) < 1 / 1496 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hi : 1 / 1497.5 < Real.sqrt (997.05 * 4.4775e-10) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  unfold cTheory
  constructor
  · rw [lt_div_iff₀ hs]
    have := mul_lt_mul_of_pos_left lo (by norm_num : (0 : ℝ) < 1496)
    linarith [show (1496 : ℝ) * (1 / 1496) = 1 by norm_num]
  · rw [div_lt_iff₀ hs]
    have := mul_lt_mul_of_pos_left hi (by norm_num : (0 : ℝ) < 1497.5)
    linarith [show (1497.5 : ℝ) * (1 / 1497.5) = 1 by norm_num]

axiom c_w : ℝ
axiom c_w_bar : (1496.5 : ℝ) ≤ c_w ∧ c_w ≤ 1496.9

theorem sound_water_within_error_bar : |cTheory - c_w| < 1 := by
  obtain ⟨a, b⟩ := cTheory_bounds
  obtain ⟨c1, c2⟩ := c_w_bar
  rw [abs_lt]; constructor <;> linarith

end WikiPhysics.Compressibility
