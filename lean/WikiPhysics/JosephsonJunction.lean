import WikiPhysics.Basic

/-!
# Josephson junction

Checks for the Hebrew article "צומת ג'וזפסון":

* Josephson inductance: from `I = I_c sin φ` and `V = (ħ/2e) dφ/dt`, `V = L_J dI/dt` with
  `L_J = (ħ/2e)/(I_c cos φ)`;
* tilted washboard: `dU/dφ = (ħ/2e)(I_c sin φ − I)` never vanishes when `I > I_c` — no minima, the phase
  runs and a voltage appears;
* SQUID: `I_c sin(γ + πΦ/Φ₀) + I_c sin(γ − πΦ/Φ₀) = 2 I_c cos(πΦ/Φ₀) sin γ`;
* constants: `Φ₀ = h/2e` is 2.0678–2.0679 × 10⁻¹⁵ Wb; `K_J = 2e/h` lies inside the conventional value
  `K_J-90 = 483 597.9 GHz/V` with the 4 × 10⁻⁷ relative uncertainty assigned to it in 1990;
* a 10 V standard at 70 GHz needs about 69 000 junctions on the first step;
* `E_J/h = I_c/(4πe)`: 40 nA gives 19.8–19.9 GHz; transmon with E_J/h = 20 GHz and E_C/h = 0.25 GHz:
  `√(8E_JE_C) − E_C` = 6.07–6.08 GHz.
-/

namespace WikiPhysics.JosephsonJunction

theorem inductance (hb e Ic φ dφ : ℝ) (he : e ≠ 0) (hc : Ic * Real.cos φ ≠ 0) :
    hb / (2 * e) * dφ = (hb / (2 * e) / (Ic * Real.cos φ)) * (Ic * Real.cos φ * dφ) := by
  have h1 : Ic ≠ 0 := left_ne_zero_of_mul hc
  have h2 : Real.cos φ ≠ 0 := right_ne_zero_of_mul hc
  field_simp <;> ring

theorem no_minimum (Ic I φ : ℝ) (hI : Ic < I) (hc : 0 ≤ Ic) : Ic * Real.sin φ - I < 0 := by
  have := Real.sin_le_one φ
  nlinarith

theorem squid (Ic γ x : ℝ) :
    Ic * Real.sin (γ + x) + Ic * Real.sin (γ - x) = 2 * Ic * Real.cos x * Real.sin γ := by
  rw [Real.sin_add, Real.sin_sub]; ring

noncomputable def Phi0 : ℝ := h / (2 * e)
noncomputable def KJ : ℝ := 2 * e / h

theorem flux_quantum : 2.0678e-15 < Phi0 ∧ Phi0 < 2.0679e-15 := by
  simp only [Phi0, h, e]; constructor <;> norm_num

/-- K_J-90 = 483 597.9 GHz/V, relative uncertainty 4 × 10⁻⁷ (CIPM 1988). -/
axiom KJ90 : ℝ
axiom KJ90_bar : (pm 483597.9e9 (483597.9e9 * 4e-7)).mem KJ90

theorem KJ_within_error_bar : (pm 483597.9e9 (483597.9e9 * 4e-7)).mem KJ := by
  simp only [pm, Bar.mem, KJ, h, e]; constructor <;> norm_num

theorem voltage_standard : 69000 < 10 * KJ / 70e9 ∧ 10 * KJ / 70e9 < 69100 := by
  simp only [KJ, h, e]; constructor <;> norm_num

/-- `E_J / h = I_c / (4π e)` for `I_c` = 40 nA. -/
theorem EJ_40nA :
    19.8e9 < 40e-9 / (4 * Real.pi * e) ∧ 40e-9 / (4 * Real.pi * e) < 19.9e9 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  simp only [e]
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

theorem transmon : 6.07 < Real.sqrt (8 * 20 * 0.25) - 0.25 ∧ Real.sqrt (8 * 20 * 0.25) - 0.25 < 6.08 := by
  have s1 : (6.32 : ℝ) < Real.sqrt (8 * 20 * 0.25) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt (8 * 20 * 0.25) < 6.33 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

end WikiPhysics.JosephsonJunction
