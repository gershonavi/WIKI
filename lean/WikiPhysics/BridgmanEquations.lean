import WikiPhysics.Basic

/-!
# Bridgman's thermodynamic equations (המשוואות התרמודינמיות של ברידג'מן)

Bridgman's table writes every partial derivative `(∂x/∂y)_z` of a simple one-component
system as a ratio `(∂x)_z / (∂y)_z`, where `(∂x)_z` is the Jacobian `∂(x,z)/∂(T,P)`.
All entries are expressed through `T, P, V, S` and three measured material properties:
`C_P`, `α = (1/V)(∂V/∂T)_P`, `β = κ_T = −(1/V)(∂V/∂P)_T`.

Here the first derivatives with respect to `(T, P)` are real numbers, related by the
Maxwell relation `(∂S/∂P)_T = −(∂V/∂T)_P` and by `dU = T dS − P dV`, `dH = T dS + V dP`.
We prove (pure algebra, no axiom):
* the Jacobian is antisymmetric;
* `(∂U)_V = −C_P V β + T V² α²`;
* `C_V = (∂U)_V/(∂T)_V = C_P − T V α²/β`;
* Joule–Thomson: `(∂T/∂P)_H = V(Tα − 1)/C_P`;
* adiabatic compressibility: `(∂V/∂P)_S = −Vβ + T V² α²/C_P`;
* for an ideal gas (`α = 1/T`, `β = 1/P`, `PV = nRT`): `C_P − C_V = nR` and `μ_JT = 0`;
* liquid water at 25 °C: `C_P − C_V` per mole lies between 0.787 and 0.789 J/(mol K).

**Experimental axiom**: the speed of sound in pure water at 25 °C and 1 atm,
`1496.7 m/s` (Del Grosso & Mader 1972). The bar `± 0.5 m/s` is *ours* (a conservative
bar, not the published one). The inputs `ρ, c_P, α, κ_T` are taken from the IAPWS-95
formulation, which was itself fitted to measured sound speeds, so this checks the
consistency of the identity `κ_S = κ_T − Tα²/(ρ c_P)` with the measurement rather than
an independent prediction. Without the correction (isothermal `κ_T`) the result,
about 1488.9 m/s, falls outside the bar.
-/

namespace WikiPhysics.BridgmanEquations

open WikiPhysics

/-- Jacobian `∂(f,g)/∂(T,P)` from the partial derivatives. -/
def jac (fT fP gT gP : ℝ) : ℝ := fT * gP - fP * gT

theorem jac_antisymm (fT fP gT gP : ℝ) : jac fT fP gT gP = - jac gT gP fT fP := by
  unfold jac; ring

theorem jac_self (fT fP : ℝ) : jac fT fP fT fP = 0 := by
  unfold jac; ring

section table
variable (T P V S Cp α β : ℝ)

/-- First derivatives in terms of the material properties (Maxwell relation built in). -/
noncomputable def S_T : ℝ := Cp / T
def S_P : ℝ := -(V * α)
def V_T : ℝ := V * α
def V_P : ℝ := -(V * β)
noncomputable def U_T : ℝ := T * S_T T Cp - P * V_T V α
def U_P : ℝ := T * S_P V α - P * V_P V β
noncomputable def H_T : ℝ := T * S_T T Cp
def H_P : ℝ := T * S_P V α + V

/-- `(∂U)_V = −C_P V β + T V² α²`. -/
theorem dU_V (hT : T ≠ 0) :
    jac (U_T T P V Cp α) (U_P T P V α β) (V_T V α) (V_P V β) = -Cp * V * β + T * V ^ 2 * α ^ 2 := by
  unfold jac U_T U_P S_T S_P V_T V_P
  field_simp
  ring

/-- `C_V = C_P − T V α² / β`. -/
theorem heat_capacity_difference (hT : T ≠ 0) (hV : V ≠ 0) (hβ : β ≠ 0) :
    jac (U_T T P V Cp α) (U_P T P V α β) (V_T V α) (V_P V β) / jac 1 0 (V_T V α) (V_P V β)
      = Cp - T * V * α ^ 2 / β := by
  rw [dU_V T P V Cp α β hT]
  unfold jac V_T V_P
  field_simp
  have hh := mul_inv_cancel₀ hβ
  linear_combination (-(V * T * α ^ 2) + β * Cp) * hh

/-- Joule–Thomson coefficient `(∂T/∂P)_H = V (Tα − 1)/C_P`. -/
theorem joule_thomson (hT : T ≠ 0) (hC : Cp ≠ 0) :
    jac 1 0 (H_T T Cp) (H_P T V α) / jac 0 1 (H_T T Cp) (H_P T V α) = V * (T * α - 1) / Cp := by
  unfold jac H_T H_P S_T S_P
  field_simp
  have hh := mul_inv_cancel₀ hC
  linear_combination (V * T * α - V) * hh

/-- Adiabatic compressibility `(∂V/∂P)_S = −Vβ + T V² α² / C_P`. -/
theorem adiabatic (hT : T ≠ 0) (hC : Cp ≠ 0) :
    jac (V_T V α) (V_P V β) (S_T T Cp) (S_P V α) / jac 0 1 (S_T T Cp) (S_P V α)
      = -(V * β) + T * V ^ 2 * α ^ 2 / Cp := by
  unfold jac V_T V_P S_T S_P
  field_simp
  have hh := mul_inv_cancel₀ hC
  linear_combination (-(V * Cp * β) + V ^ 2 * α ^ 2 * T) * hh

end table

/-- Ideal gas: `C_P − C_V = T V α²/β = nR`. -/
theorem ideal_gas_difference (T P V n R : ℝ) (hT : 0 < T) (hP : 0 < P) (hgas : P * V = n * R * T) :
    T * V * (1 / T) ^ 2 / (1 / P) = n * R := by
  field_simp
  nlinarith [hgas]

/-- Ideal gas: no Joule–Thomson effect. -/
theorem ideal_gas_jt (T V Cp : ℝ) (hT : T ≠ 0) : V * (T * (1 / T) - 1) / Cp = 0 := by
  field_simp; ring

/-! ## Liquid water at 25 °C, 1 atm (IAPWS-95 inputs) -/

def ρw : ℝ := 997.048
def cpw : ℝ := 4181.3
def αw : ℝ := 2.5729e-4
def κw : ℝ := 4.5246e-10
def Tw : ℝ := 298.15
noncomputable def Vm : ℝ := 0.018015 / ρw

/-- Molar `C_P − C_V = T V_m α²/κ_T ≈ 0.788 J/(mol K)`. -/
theorem water_cp_minus_cv :
    (0.787:ℝ) < Tw * Vm * αw ^ 2 / κw ∧ Tw * Vm * αw ^ 2 / κw < 0.789 := by
  unfold Tw Vm αw κw ρw
  constructor <;> norm_num

/-- Adiabatic compressibility of water. -/
noncomputable def κS : ℝ := κw - Tw * αw ^ 2 / (ρw * cpw)
/-- Predicted speed of sound `c = 1/√(ρ κ_S)`. -/
noncomputable def c_theory : ℝ := Real.sqrt (1 / (ρw * κS))
/-- Isothermal (Newton-like) value `1/√(ρ κ_T)`, without the Bridgman correction. -/
noncomputable def c_isothermal : ℝ := Real.sqrt (1 / (ρw * κw))

/-- Measured speed of sound in water at 25 °C (m/s). -/
axiom c_measured : ℝ
/-- 1496.7 m/s with *our* bar ± 0.5 m/s. -/
noncomputable def c_bar : Bar := pm 1496.7 0.5
axiom c_measured_bar : c_bar.mem c_measured

theorem speed_of_sound_within_error_bar : c_bar.mem c_theory := by
  simp only [c_bar, pm, Bar.mem, c_theory]
  constructor
  · apply le_of_lt
    rw [Real.lt_sqrt (by norm_num)]
    unfold κS κw Tw αw ρw cpw
    norm_num
  · apply le_of_lt
    rw [Real.sqrt_lt' (by norm_num)]
    unfold κS κw Tw αw ρw cpw
    norm_num

theorem isothermal_outside_error_bar : ¬ c_bar.mem c_isothermal := by
  simp only [c_bar, pm, Bar.mem, c_isothermal]
  intro h
  have h2 := h.1
  have : Real.sqrt (1 / (ρw * κw)) < 1496.7 - 0.5 := by
    rw [Real.sqrt_lt' (by norm_num)]
    unfold κw ρw
    norm_num
  linarith

end WikiPhysics.BridgmanEquations
