import WikiPhysics.Basic

/-!
# Helmholtz resonance (תהודת הלמהולץ)

**No experimental axiom.** The file checks:
* the lumped model: air plug of mass `m = ρ A L` on the spring `k = ρ c² A²/V` gives
  `k/m = c² A/(V L)`;
* halving the volume multiplies `ω²` by 2 (frequency by `√2`);
* the wine-bottle example (`V = 0.75 L`, neck radius 0.95 cm, effective length
  `L = 0.08 + 1.7·0.0095 m`, `c = 343 m/s`): `A/(V L)` lies between 3.92 and 3.94 m⁻²,
  `√(A/(VL))` between 1.98 and 1.985, and `f = (c/2π)√(A/(VL))` between 107.9 and 108.5 Hz.
-/

namespace WikiPhysics.HelmholtzResonance

open Real

theorem lumped (ρ c A V L : ℝ) (hρ : ρ ≠ 0) (hA : A ≠ 0) (hV : V ≠ 0) (hL : L ≠ 0) :
    (ρ * c ^ 2 * A ^ 2 / V) / (ρ * A * L) = c ^ 2 * A / (V * L) := by
  first
  | (field_simp; ring)
  | field_simp

theorem half_volume (c A V L : ℝ) (hV : V ≠ 0) (hL : L ≠ 0) :
    c ^ 2 * A / ((V / 2) * L) = 2 * (c ^ 2 * A / (V * L)) := by
  first
  | (field_simp; ring)
  | field_simp

noncomputable def ratio : ℝ := π * 0.0095 ^ 2 / (7.5e-4 * (0.08 + 1.7 * 0.0095))

theorem ratio_bounds : (3.92:ℝ) < ratio ∧ ratio < 3.94 := by
  unfold ratio
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

theorem freq_bounds : (107.9:ℝ) < 343 / (2 * π) * Real.sqrt ratio ∧ 343 / (2 * π) * Real.sqrt ratio < 108.5 := by
  have hr := ratio_bounds
  have s1 : (1.979:ℝ) < Real.sqrt ratio := by rw [Real.lt_sqrt (by norm_num)]; nlinarith [hr.1]
  have s2 : Real.sqrt ratio < (1.985:ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; nlinarith [hr.2]
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : 0 < 2 * π := by positivity
  have e : 343 / (2 * π) * Real.sqrt ratio = 343 * Real.sqrt ratio / (2 * π) := by ring
  rw [e]
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

end WikiPhysics.HelmholtzResonance
