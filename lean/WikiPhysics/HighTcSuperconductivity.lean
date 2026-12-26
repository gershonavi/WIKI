import WikiPhysics.Basic

/-!
# High-temperature superconductivity — מוליכות-על בטמפרטורה גבוהה

Checks of the worked numbers in the article:
* `presland_factor`: the empirical dome `T_c/T_c,max = 1 − 82.6 (p − 0.16)²` gives 0.70264 at
  p = 0.10; `dome_edges`: it is positive at p = 0.05 and 0.27 and negative at p = 0.049 and 0.271
  (the dome spans 0.05 ≲ p ≲ 0.27);
* `dwave_node`: `cos(2·π/4) = 0` (gap node on the diagonal);
* `hc2_example`: `H_c2 = Φ₀/(2πξ²)` with `Φ₀ = h/(2e)` (exact) and ξ = 1.5 nm lies in (146, 147) T;
* `kappa_example`: λ/ξ = 150 nm / 1.5 nm = 100;
* `bcs_gap_93K`: the weak-coupling BCS gap `Δ = 1.764 k_B T_c` for T_c = 93 K lies in
  (14.13, 14.14) meV;
* `cryogen_ratio`: latent heat per litre, liquid nitrogen (199.2 kJ/kg × 0.807 kg/L) over liquid
  helium (20.7 kJ/kg × 0.125 kg/L), lies in (62, 63) (handbook values used as inputs).

**Experimental axiom (our bar).** The maximal critical temperature of YBa₂Cu₃O₇₋δ,
`TcYBCO ∈ [92, 94]` K, a bar chosen by us around the commonly quoted 93 K.
`ybco_above_ln2`: it exceeds the normal boiling point of nitrogen, 77.36 K;
`ybco_underdoped`: the Presland formula then gives T_c(p = 0.10) ∈ (64.6, 66.1) K.
-/

namespace WikiPhysics.HighTcSuperconductivity

open Real

def presland (p : ℝ) : ℝ := 1 - 82.6 * (p - 0.16) ^ 2

theorem presland_factor : presland 0.10 = 0.70264 := by
  unfold presland; norm_num

theorem dome_edges : 0 < presland 0.05 ∧ 0 < presland 0.27 ∧ presland 0.049 < 0 ∧ presland 0.271 < 0 := by
  unfold presland; norm_num

theorem dwave_node : Real.cos (2 * (π / 4)) = 0 := by
  rw [show 2 * (π / 4) = π / 2 by ring, Real.cos_pi_div_two]

theorem hc2_example : (146 : ℝ) < h / (2 * e) / (2 * π * (1.5e-9) ^ 2) ∧
    h / (2 * e) / (2 * π * (1.5e-9) ^ 2) < 147 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : 0 < 2 * π * (1.5e-9 : ℝ) ^ 2 := by positivity
  unfold h e
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem kappa_example : (150e-9 : ℝ) / 1.5e-9 = 100 := by norm_num

theorem bcs_gap_93K : (0.01413 : ℝ) < 1.764 * kB * 93 / e ∧ 1.764 * kB * 93 / e < 0.01414 := by
  unfold kB e; norm_num

theorem cryogen_ratio : (62 : ℝ) < 199.2 * 0.807 / (20.7 * 0.125) ∧ (199.2 : ℝ) * 0.807 / (20.7 * 0.125) < 63 := by
  norm_num

/-- Maximal critical temperature of optimally doped YBCO (K). -/
axiom TcYBCO : ℝ
/-- Our bar around 93 K. -/
axiom TcYBCO_bar : (92 : ℝ) ≤ TcYBCO ∧ TcYBCO ≤ 94

theorem ybco_above_ln2 : (77.36 : ℝ) < TcYBCO := by
  have := TcYBCO_bar.1; linarith

theorem ybco_underdoped : (64.6 : ℝ) < TcYBCO * presland 0.10 ∧ TcYBCO * presland 0.10 < 66.1 := by
  rw [presland_factor]
  obtain ⟨a, b⟩ := TcYBCO_bar
  constructor <;> nlinarith

end WikiPhysics.HighTcSuperconductivity
