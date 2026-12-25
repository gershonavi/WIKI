import WikiPhysics.Basic

/-!
# Open system (מערכת פתוחה)

**No experimental axiom.** The article explains the concept and its balance laws; its
numbers are worked examples. The file checks:
* entropy production of steady heat flow `Q̇` from `T_h` to `T_c`:
  `σ = Q̇(1/T_c − 1/T_h) > 0` for `T_h > T_c > 0`, `Q̇ > 0`; for 100 W from 400 K to 300 K,
  `σ = 1/12 W/K`;
* the steady-flow heater `Q̇ = ṁ c ΔT = 0.1 · 4184 · 30 = 12552 W`;
* a decaying two-level system (Lindblad, rate `γ`): `ρ_ee = e^{−γt}` has derivative
  `−γ ρ_ee`, and with `ρ_gg = 1 − e^{−γt}` the trace stays 1 (its derivative is zero).
-/

namespace WikiPhysics.OpenSystem

open Real

theorem entropy_production_pos (Q Th Tc : ℝ) (hQ : 0 < Q) (hc : 0 < Tc) (h : Tc < Th) :
    0 < Q * (1 / Tc - 1 / Th) := by
  have hTh : 0 < Th := lt_trans hc h
  have : 1 / Th < 1 / Tc := one_div_lt_one_div_of_lt hc h
  have : 0 < 1 / Tc - 1 / Th := by linarith
  positivity

theorem entropy_example : (100:ℝ) * (1 / 300 - 1 / 400) = 1 / 12 := by norm_num

theorem heater : (0.1:ℝ) * 4184 * 30 = 12552 := by norm_num

theorem decay (γ t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-γ * s)) (-γ * Real.exp (-γ * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ => -γ * s) (-γ * 1) t := (hasDerivAt_id' t).const_mul (-γ)
  have h2 := h1.exp
  convert h2 using 1
  ring

theorem trace_preserved (γ t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-γ * s) + (1 - Real.exp (-γ * s))) 0 t := by
  have h := ((decay γ t).add ((hasDerivAt_const t (1:ℝ)).sub (decay γ t)))
  convert h using 1
  ring

end WikiPhysics.OpenSystem
