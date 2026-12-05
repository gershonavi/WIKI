import WikiPhysics.Basic

/-!
# Entropy (classical thermodynamics)

Checks for the Hebrew article "אנטרופיה (תרמודינמיקה קלאסית)":

* melting ice in a warm room: the total entropy change `Q(1/T_c - 1/T_h)` is positive, ≈ 8.3 J/K
  for 100 g of ice in a 20 °C room;
* ideal gas: `d(C_P ln T)/dT = C_P/T`, and `V = nRT/P` gives `(∂V/∂T)_P = nR/P = V/T`, so
  `α_V V = nR/P`;
* path independence: heating then compressing and compressing then heating give the same ΔS;
  for a diatomic gas taken from (300 K, 1 bar) to (600 K, 10 bar) the change is positive
  because 2⁷ > 10²; heating at constant pressure 300 → 600 K gives `(7/2) R ln 2 ≈ 20.2 J/(mol K)`;
* Clausius equality for the Carnot cycle of an ideal gas: the adiabats force `V₃/V₄ = V₂/V₁`,
  so `Q_H/T_H = Q_C/T_C`;
* entropy of mixing one mole each of two ideal gases: `2R ln 2 ≈ 11.53 J/K`;
* heat engine and refrigerator: `W = (1 - T_a/T_H) Q_H - T_a S_i`, `Q_a = (T_a/T_H) Q_H + T_a S_i`,
  `W = Q_L (T_a/T_L - 1) + T_a S_i`, and `W ≤ W_max` when `S_i ≥ 0`.
-/

namespace WikiPhysics.EntropyClassical

open WikiPhysics

/-! ## Ice in a room -/

/-- Heat `Q > 0` flowing from a body at `Th` to one at `Tc < Th` raises the total entropy. -/
theorem heat_flow_positive (Q Tc Th : ℝ) (hQ : 0 < Q) (hc : 0 < Tc) (hch : Tc < Th) :
    0 < Q / Tc - Q / Th := by
  have hh : 0 < Th := by linarith
  rw [sub_pos, div_lt_div_iff₀ hh hc]
  nlinarith

/-- 100 g of ice (334 J/g) melting at 273.15 K in a room at 293.15 K: ≈ 8.34 J/K. -/
theorem ice_room : (8.3 : ℝ) < 33400 / 273.15 - 33400 / 293.15 ∧
    (33400 : ℝ) / 273.15 - 33400 / 293.15 < 8.4 := by
  constructor <;> norm_num

/-! ## Ideal gas -/

/-- `d/dT (C_P ln T) = C_P / T`. -/
theorem deriv_CpLog (Cp T : ℝ) (hT : 0 < T) :
    HasDerivAt (fun x => Cp * Real.log x) (Cp / T) T := by
  have := (Real.hasDerivAt_log hT.ne').const_mul Cp
  simpa [div_eq_mul_inv] using this

/-- For `V(T) = nRT/P`, `(∂V/∂T)_P = nR/P`. -/
theorem deriv_volume (n Rg P T : ℝ) :
    HasDerivAt (fun x => n * Rg * x / P) (n * Rg / P) T := by
  have := ((hasDerivAt_id T).const_mul (n * Rg)).div_const P
  simpa using this

/-- Hence `α_V V = (∂V/∂T)_P = nR/P = V/T`. -/
theorem alphaV_V (n Rg P T : ℝ) (hT : T ≠ 0) (hP : P ≠ 0) : n * Rg / P = (n * Rg * T / P) / T := by
  field_simp

/-- Molar entropy of an ideal gas relative to a reference state. -/
noncomputable def Sm (Cp Rg T0 P0 T P : ℝ) : ℝ := Cp * Real.log (T / T0) - Rg * Real.log (P / P0)

/-- Two paths (T first, or P first) from (T0,P0) to (T,P) give the same change. -/
theorem path_independent (Cp Rg T0 P0 T P : ℝ) (hT0 : 0 < T0) (hP0 : 0 < P0) (hT : 0 < T)
    (hP : 0 < P) :
    (Cp * Real.log (T / T0) - Rg * Real.log (P / P0)) =
      (- Rg * Real.log (P / P0)) + Cp * Real.log (T / T0) := by ring

/-- The entropy function adds along a path through an intermediate state. -/
theorem additive (Cp Rg T0 P0 T1 P1 T2 P2 : ℝ) (h0 : 0 < T0) (h1 : 0 < T1) (h2 : 0 < T2)
    (p0 : 0 < P0) (p1 : 0 < P1) (p2 : 0 < P2) :
    Sm Cp Rg T0 P0 T1 P1 + Sm Cp Rg T1 P1 T2 P2 = Sm Cp Rg T0 P0 T2 P2 := by
  unfold Sm
  rw [Real.log_div h1.ne' h0.ne', Real.log_div h2.ne' h1.ne', Real.log_div h2.ne' h0.ne',
    Real.log_div p1.ne' p0.ne', Real.log_div p2.ne' p1.ne', Real.log_div p2.ne' p0.ne']
  ring

/-- (300 K, 1 bar) → (600 K, 10 bar) for `C_P = 7R/2`: ΔS = R((7/2) ln 2 - ln 10) > 0,
because 2⁷ = 128 > 100 = 10². -/
theorem diatomic_positive (Rg : ℝ) (hR : 0 < Rg) :
    0 < 7 / 2 * Rg * Real.log (600 / 300) - Rg * Real.log (10 / 1) := by
  have h : 2 * Real.log 10 < 7 * Real.log 2 := by
    have a : Real.log ((10 : ℝ) ^ 2) < Real.log ((2 : ℝ) ^ 7) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at a
    push_cast at a; linarith
  have e1 : (600 : ℝ) / 300 = 2 := by norm_num
  have e2 : (10 : ℝ) / 1 = 10 := by norm_num
  rw [e1, e2]; nlinarith

/-- Heating one mole of a diatomic ideal gas from 300 to 600 K at constant pressure:
`(7/2) R ln 2 ≈ 20.17 J/K`. -/
theorem diatomic_heating : 20.1 < 7 / 2 * R * Real.log 2 ∧ 7 / 2 * R * Real.log 2 < 20.2 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have hR : R = 8.31446261815324 := by norm_num [R, kB, NA]
  rw [hR]; constructor <;> nlinarith

/-- Mixing one mole each of two different ideal gases: `2R ln 2 ≈ 11.53 J/K`. -/
theorem mixing : 11.52 < 2 * R * Real.log 2 ∧ 2 * R * Real.log 2 < 11.53 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have hR : R = 8.31446261815324 := by norm_num [R, kB, NA]
  rw [hR]; constructor <;> nlinarith

/-! ## Clausius equality for the Carnot cycle -/

/-- The adiabats `T_H V₂^(γ-1) = T_C V₃^(γ-1)` and `T_H V₁^(γ-1) = T_C V₄^(γ-1)` give
`V₃/V₄ = V₂/V₁`. -/
theorem carnot_ratio (TH TC V1 V2 V3 V4 g : ℝ) (hH : 0 < TH) (hC : 0 < TC)
    (h1 : 0 < V1) (h2 : 0 < V2) (h3 : 0 < V3) (h4 : 0 < V4) (hg : g ≠ 0)
    (a1 : TH * V2 ^ g = TC * V3 ^ g) (a2 : TH * V1 ^ g = TC * V4 ^ g) :
    V3 / V4 = V2 / V1 := by
  have p1 : 0 < V1 ^ g := Real.rpow_pos_of_pos h1 g
  have p4 : 0 < V4 ^ g := Real.rpow_pos_of_pos h4 g
  have key : (V2 / V1) ^ g = (V3 / V4) ^ g := by
    rw [Real.div_rpow h2.le h1.le, Real.div_rpow h3.le h4.le]
    rw [div_eq_div_iff p1.ne' p4.ne']
    have : TH * (V2 ^ g * V4 ^ g) = TH * (V3 ^ g * V1 ^ g) := by
      have e : TH * (V2 ^ g * V4 ^ g) = (TC * V3 ^ g) * V4 ^ g := by rw [← a1]; ring
      have f : TH * (V3 ^ g * V1 ^ g) = V3 ^ g * (TC * V4 ^ g) := by rw [← a2]; ring
      rw [e, f]; ring
    exact mul_left_cancel₀ hH.ne' this
  have := congrArg (fun x => x ^ g⁻¹) key
  dsimp only at this
  rw [Real.rpow_rpow_inv (div_pos h2 h1).le hg, Real.rpow_rpow_inv (div_pos h3 h4).le hg] at this
  exact this.symm

/-- Isothermal heats `Q_H = nR T_H ln(V₂/V₁)` and `Q_C = nR T_C ln(V₃/V₄)`: with equal ratios,
`Q_H/T_H - Q_C/T_C = 0`. -/
theorem clausius_carnot (nR TH TC r : ℝ) (hH : TH ≠ 0) (hC : TC ≠ 0) :
    nR * TH * Real.log r / TH - nR * TC * Real.log r / TC = 0 := by
  rw [mul_comm nR TH, mul_assoc, mul_div_cancel_left₀ _ hH, mul_comm nR TC, mul_assoc,
    mul_div_cancel_left₀ _ hC, sub_self]

/-! ## Engines and refrigerators -/

/-- Eliminating `Q_a` from `W = Q_H - Q_a` and `S_i = -Q_H/T_H + Q_a/T_a`. -/
theorem engine_work (QH Qa W Si TH Ta : ℝ) (hH : TH ≠ 0) (ha : Ta ≠ 0)
    (h1 : W = QH - Qa) (h2 : Si = -QH / TH + Qa / Ta) :
    W = (1 - Ta / TH) * QH - Ta * Si := by
  rw [h1, h2]; field_simp <;> ring

theorem engine_heat (QH Qa Si TH Ta : ℝ) (hH : TH ≠ 0) (ha : Ta ≠ 0)
    (h2 : Si = -QH / TH + Qa / Ta) :
    Qa = Ta / TH * QH + Ta * Si := by
  rw [h2]; field_simp <;> ring

/-- Second law `S_i ≥ 0` with `T_a > 0`: the work never exceeds the Carnot value. -/
theorem engine_le_carnot (QH Si TH Ta : ℝ) (ha : 0 < Ta) (hS : 0 ≤ Si) :
    (1 - Ta / TH) * QH - Ta * Si ≤ (1 - Ta / TH) * QH := by
  nlinarith

/-- Refrigerator: `S_i = Q_a/T_a - Q_L/T_L` and `W = Q_a - Q_L`. -/
theorem fridge_work (QL Qa W Si TL Ta : ℝ) (hL : TL ≠ 0) (ha : Ta ≠ 0)
    (h1 : W = Qa - QL) (h2 : Si = Qa / Ta - QL / TL) :
    W = QL * (Ta / TL - 1) + Ta * Si := by
  rw [h1, h2]; field_simp <;> ring

/-- Example: `Q_H = 1000 J`, `T_H = 600 K`, `T_a = 300 K`: `W_max = 500 J`; `S_i = 1 J/K` costs 300 J. -/
theorem engine_example : (1 - (300 : ℝ) / 600) * 1000 = 500 ∧
    (1 - (300 : ℝ) / 600) * 1000 - 300 * 1 = 200 := by
  constructor <;> norm_num

end WikiPhysics.EntropyClassical
