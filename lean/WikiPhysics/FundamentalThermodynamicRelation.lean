import WikiPhysics.Basic

/-!
# Fundamental thermodynamic relation

Checks for the Hebrew article "הקשר התרמודינמי היסודי":

* Legendre transforms: from `dU = T dS - P dV` follow `dH = T dS + V dP`, `dF = -S dT - P dV`,
  `dG = -S dT + V dP` (as identities between the differentials, treated as real numbers);
* monatomic ideal gas, `U(S,V) = c V^{-2/3} e^{2S/(3Nk)}`: `∂U/∂S = 2U/(3Nk) = T`, and with
  `∂U/∂V = -2U/(3V) = -P` this gives `PV = NkT` and `U = (3/2) NkT`; the Maxwell relation
  `(∂T/∂V)_S = -(∂P/∂S)_V` holds;
* free expansion of one mole to twice the volume: `ΔS = R ln 2`, between 5.76 and 5.77 J/K;
* statistical derivation: for the ideal gas the correction `(∂X/∂E)/(βX) = 2/(3N)`;
* Boltzmann distribution: `-ln p_i = βE_i + ln Z`, so the Gibbs entropy
  `S = -k Σ p ln p = k ln Z + ⟨E⟩/T`.
-/

namespace WikiPhysics.FundamentalThermodynamicRelation

open WikiPhysics

/-- Enthalpy `H = U + PV`: `dH = dU + P dV + V dP`. -/
theorem dH (T S P V dS dV dP : ℝ) :
    (T * dS - P * dV) + P * dV + V * dP = T * dS + V * dP := by ring

/-- Helmholtz `F = U - TS`: `dF = dU - T dS - S dT`. -/
theorem dF (T S P dS dV dT : ℝ) :
    (T * dS - P * dV) - T * dS - S * dT = -S * dT - P * dV := by ring

/-- Gibbs `G = U - TS + PV`. -/
theorem dG (T S P V dS dV dT dP : ℝ) :
    (T * dS - P * dV) - T * dS - S * dT + P * dV + V * dP = -S * dT + V * dP := by ring

/-- `∂U/∂S` for `U = c V^{-2/3} e^{2S/(3Nk)}` at fixed `V` (here `A = c V^{-2/3}`). -/
theorem dU_dS (A Nk S : ℝ) (hNk : Nk ≠ 0) :
    HasDerivAt (fun s => A * Real.exp (2 * s / (3 * Nk)))
      (2 / (3 * Nk) * (A * Real.exp (2 * S / (3 * Nk)))) S := by
  have h1 : HasDerivAt (fun s : ℝ => 2 * s / (3 * Nk)) (2 * 1 / (3 * Nk)) S :=
    ((hasDerivAt_id' S).const_mul 2).div_const (3 * Nk)
  have h2 := ((Real.hasDerivAt_exp _).comp S h1).const_mul A
  exact h2.congr_deriv (by ring)

/-- `∂U/∂V` at fixed `S` for `U = B V^{-2/3}`: `-(2/3) U / V`. -/
theorem dU_dV (B V : ℝ) (hV : 0 < V) :
    HasDerivAt (fun v => B * v ^ (-(2 : ℝ) / 3)) (-(2 / 3) * (B * V ^ (-(2 : ℝ) / 3)) / V) V := by
  have h := (Real.hasDerivAt_rpow_const (p := -(2 : ℝ) / 3) (Or.inl hV.ne')).const_mul B
  refine h.congr_deriv ?_
  rw [show -(2 : ℝ) / 3 - 1 = -(2 : ℝ) / 3 + (-1) by ring, Real.rpow_add hV, Real.rpow_neg_one]
  field_simp <;> ring

/-- Equation of state and energy from the two derivatives. -/
theorem ideal_gas (U V Nk T P : ℝ) (hV : V ≠ 0) (hNk : Nk ≠ 0)
    (hT : T = 2 * U / (3 * Nk)) (hP : P = 2 * U / (3 * V)) :
    P * V = Nk * T ∧ U = 3 / 2 * Nk * T := by
  subst hT hP
  constructor <;> field_simp <;> ring

/-- Maxwell relation `(∂T/∂V)_S = -(∂P/∂S)_V` for the ideal gas, from
`∂U/∂S = 2U/(3Nk)` and `∂U/∂V = -2U/(3V)`. -/
theorem maxwell (U V Nk : ℝ) :
    2 / (3 * Nk) * (-(2 * U) / (3 * V)) = -(2 / (3 * V) * (2 * U / (3 * Nk))) := by
  ring

/-- Free expansion of one mole to twice its volume: `ΔS = R ln 2`. -/
theorem free_expansion : 5.76 < R * Real.log 2 ∧ R * Real.log 2 < 5.77 := by
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have hR : R = 8.31446261815324 := by norm_num [R, kB, NA]
  rw [hR]
  constructor <;> nlinarith

/-- Ideal gas: `X = P = 2E/(3V)`, `β = 3N/(2E)`, so `βX = N/V` while `∂X/∂E = 2/(3V)`. -/
theorem correction (N E V : ℝ) (hN : N ≠ 0) (hE : E ≠ 0) (hV : V ≠ 0) :
    (2 / (3 * V)) / ((3 * N / (2 * E)) * (2 * E / (3 * V))) = 2 / (3 * N) := by
  field_simp <;> ring

/-- Boltzmann weights: `-ln(e^{-βE}/Z) = βE + ln Z`. -/
theorem boltzmann_log (β E Z : ℝ) (hZ : 0 < Z) :
    -Real.log (Real.exp (-β * E) / Z) = β * E + Real.log Z := by
  rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
  ring

end WikiPhysics.FundamentalThermodynamicRelation
