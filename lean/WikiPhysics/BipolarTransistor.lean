import Mathlib

/-!
# Bipolar junction transistor (טרנזיסטור דו-קוטבי)

What is checked:
* `alpha_of_beta`, `beta_of_alpha`: `β = α/(1−α)` and `α = β/(β+1)` are inverse, and
  `alpha_from_currents`: with `I_E = I_C + I_B`, `I_C/I_E = β/(β+1)` where `β = I_C/I_B`.
* `beta_examples`: `α = 0.99 → β = 99`, `α = 0.995 → β = 199`.
* `recombination_ratio`: `(½ q A n₀ W/τ)/(q A D n₀/W) = W²/(2Dτ)`.
* `example_beta`: `γ = 1/1.01`, `α_T = 0.99995`, so `99 < α/(1−α) < 100`.
* `thermal_voltage`: `k_B·300/q` lies between 25.85 mV and 25.86 mV (exact SI constants).
* `saturation_current_within_bar`: from the axiom on `n_i`, `I_S = qAD n_i²/(N_A W)` for the
  article's device lies between 2.9e-16 A and 3.3e-16 A.
* `vbe_decade`: `V_T ln(10 I/I_S) − V_T ln(I/I_S) = V_T ln 10`.
* `transconductance`: `d/dV (I_S e^{V/V_T}) = I_S e^{V/V_T}/V_T`, i.e. `g_m = I_C/V_T`.
* `gm_number`, `rpi_number`, `gain_number`, `intrinsic_gain`: the small-signal numbers of the
  worked example (I_C = 1 mA, β = 100, R_C = 5 kΩ, V_A = 50 V).
* `ebers_moll_active`: with `V_BC = 0` the Ebers–Moll equations give `I_C = α_F I_E`.

**Experimental axiom (our bar).** `ni_silicon`: the intrinsic carrier concentration of
silicon at 300 K lies between 9.6e9 and 1.01e10 cm⁻³. Published values range from about
9.65e9 to 1.0e10 cm⁻³; the bar is ours and spans that spread. Device parameters (area, base
width, doping, diffusion constants, lifetime) are illustrative inputs, not measurements.

Not checked: the diffusion equation and its sinh/cosh solution, the Early-effect geometry,
temperature dependence, the HBT factor and the figure.
-/

namespace WikiPhysics.BipolarTransistor

noncomputable section

theorem alpha_of_beta (β : ℝ) (h : β + 1 ≠ 0) :
    (β / (β + 1)) / (1 - β / (β + 1)) = β := by
  have h2 : 1 - β / (β + 1) = 1 / (β + 1) := by
    first | (field_simp; ring) | field_simp
  rw [h2]
  first | field_simp | (field_simp; ring)

theorem beta_of_alpha (α : ℝ) (h : 1 - α ≠ 0) :
    (α / (1 - α)) / (α / (1 - α) + 1) = α := by
  have h2 : α / (1 - α) + 1 = 1 / (1 - α) := by
    first | (field_simp; ring) | field_simp
  rw [h2]
  first | field_simp | (field_simp; ring)

theorem alpha_from_currents (IC IB : ℝ) (hB : IB ≠ 0) (hE : IC + IB ≠ 0) :
    IC / (IC + IB) = (IC / IB) / (IC / IB + 1) := by
  have h2 : IC / IB + 1 = (IC + IB) / IB := by
    first | (field_simp; ring) | field_simp
  rw [h2]
  first | field_simp | (field_simp; ring)

theorem beta_examples :
    (0.99 : ℝ) / (1 - 0.99) = 99 ∧ (0.995 : ℝ) / (1 - 0.995) = 199 := by
  constructor <;> norm_num

theorem recombination_ratio (q A n0 W τ D : ℝ) (hq : q ≠ 0) (hA : A ≠ 0) (hn : n0 ≠ 0)
    (hW : W ≠ 0) (hτ : τ ≠ 0) (hD : D ≠ 0) :
    (1 / 2 * q * A * n0 * W / τ) / (q * A * D * n0 / W) = W ^ 2 / (2 * D * τ) := by
  first | (field_simp; ring) | field_simp

theorem example_beta :
    (99 : ℝ) < (1 / 1.01 * 0.99995) / (1 - 1 / 1.01 * 0.99995) ∧
      (1 / 1.01 * 0.99995) / (1 - 1 / 1.01 * 0.99995) < (100 : ℝ) := by
  constructor <;> norm_num

def VT : ℝ := 1.380649e-23 * 300 / 1.602176634e-19

theorem thermal_voltage : (0.02585 : ℝ) < VT ∧ VT < (0.02586 : ℝ) := by
  unfold VT
  constructor <;> norm_num

/-- Intrinsic carrier concentration of Si at 300 K (cm⁻³); our bar. -/
axiom ni : ℝ
axiom ni_silicon : (9.6e9 : ℝ) < ni ∧ ni < (1.01e10 : ℝ)

/-- `I_S = q A D n_i² / (N_A W)` with `A = 1e-5 cm²`, `D = 10 cm²/s`, `N_A = 5e17 cm⁻³`,
`W = 1e-5 cm`. -/
def IS : ℝ := 1.602176634e-19 * 1e-5 * 10 * ni ^ 2 / (5e17 * 1e-5)

theorem saturation_current_within_bar : (2.9e-16 : ℝ) < IS ∧ IS < (3.3e-16 : ℝ) := by
  obtain ⟨h1, h2⟩ := ni_silicon
  have hc : (1.602176634e-19 * 1e-5 * 10 / (5e17 * 1e-5) : ℝ) = 3.204353268e-36 := by
    norm_num
  have e : IS = 3.204353268e-36 * ni ^ 2 := by
    unfold IS; rw [← hc]; ring
  have hsq1 : (9.216e19 : ℝ) < ni ^ 2 := by nlinarith
  have hsq2 : ni ^ 2 < (1.0201e20 : ℝ) := by nlinarith
  rw [e]
  constructor <;> nlinarith

theorem vbe_decade (V I S : ℝ) (hI : 0 < I) (hS : 0 < S) :
    V * Real.log (10 * I / S) - V * Real.log (I / S) = V * Real.log 10 := by
  have h1 : 10 * I / S = 10 * (I / S) := by ring
  rw [h1, Real.log_mul (by norm_num) (ne_of_gt (div_pos hI hS))]
  ring

theorem transconductance (Is Vt V : ℝ) :
    HasDerivAt (fun v : ℝ => Is * Real.exp (v / Vt)) (Is * Real.exp (V / Vt) / Vt) V := by
  have h : HasDerivAt (fun v : ℝ => v / Vt) (1 / Vt) V := by
    simpa using (hasDerivAt_id V).div_const Vt
  have h2 := (h.exp).const_mul Is
  convert h2 using 1
  ring

theorem gm_number : (0.0386 : ℝ) < 1e-3 / VT ∧ 1e-3 / VT < (0.0387 : ℝ) := by
  unfold VT
  constructor <;> norm_num

theorem rpi_number : (2580 : ℝ) < 100 * VT / 1e-3 ∧ 100 * VT / 1e-3 < (2590 : ℝ) := by
  unfold VT
  constructor <;> norm_num

theorem gain_number : (193 : ℝ) < 1e-3 / VT * 5000 ∧ 1e-3 / VT * 5000 < (194 : ℝ) := by
  unfold VT
  constructor <;> norm_num

theorem intrinsic_gain : (1933 : ℝ) < 50 / VT ∧ 50 / VT < (1935 : ℝ) := by
  unfold VT
  constructor <;> norm_num

theorem ebers_moll_active (IES ICS αF αR x : ℝ) :
    αF * IES * (x - 1) - ICS * (1 - 1) = αF * (IES * (x - 1) - αR * ICS * (1 - 1)) := by
  ring

end

end WikiPhysics.BipolarTransistor
