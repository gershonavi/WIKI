import WikiPhysics.Basic

/-!
# מערכת סגורה

* Element balance in a closed reacting system: `Σ_j n_j a_{ij} = A_i` for each element —
  checked for the combustion of methane, `CH₄ + 2 O₂ → CO₂ + 2 H₂O`.
* Isothermal expansion of 1 mol of ideal gas at 300 K to twice its volume: `W = nRT ln 2 ≈ 1.73 kJ`,
  with `R = k_B N_A` exact.
* Mechanics: internal forces cancel in pairs (Newton III), so the total momentum is constant.
-/

namespace WikiPhysics.ClosedSystem
open WikiPhysics

/-- Atom counts before (1 CH₄ + 2 O₂) and after (1 CO₂ + 2 H₂O), for C, H and O. -/
theorem methane_balance :
    (1 * 1 + 2 * 0 : ℕ) = 1 * 1 + 2 * 0 ∧      -- carbon
    (1 * 4 + 2 * 0 : ℕ) = 1 * 0 + 2 * 2 ∧      -- hydrogen
    (1 * 0 + 2 * 2 : ℕ) = 1 * 2 + 2 * 1 := by  -- oxygen
  refine ⟨rfl, rfl, rfl⟩

/-- The molar gas constant `R = k_B N_A` lies between 8.3144 and 8.3145 J/(mol K). -/
theorem gas_constant : 8.3144 < R ∧ R < 8.3145 := by
  unfold R kB NA; constructor <;> norm_num

/-- Isothermal work `nRT ln 2` for n = 1, T = 300 K: between 1728 and 1729 J. -/
theorem isothermal_work : 1728 < R * 300 * Real.log 2 ∧ R * 300 * Real.log 2 < 1729 := by
  obtain ⟨r1, r2⟩ := gas_constant
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  constructor <;> nlinarith

/-- First law for a closed system: `ΔU = Q − W`. In the isothermal ideal-gas case `ΔU = 0`,
so the heat absorbed equals the work done. -/
theorem first_law_isothermal (Q W : ℝ) (h : Q - W = 0) : Q = W := by linarith

/-- Newton's third law: with `F₁₂ = −F₂₁`, the rate of change of total momentum
`F₁₂ + F₂₁` vanishes. -/
theorem momentum_conserved (F12 F21 : ℝ) (h3 : F12 = -F21) : F12 + F21 = 0 := by linarith

end WikiPhysics.ClosedSystem
