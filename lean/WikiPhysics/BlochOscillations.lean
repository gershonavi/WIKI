import WikiPhysics.Basic

/-!
# Bloch oscillations (תנודות בלוך)

No experimental axiom. Superlattice period 10 nm, field 10⁶ V/m, the ⁸⁷Rb mass
1.4431609 × 10⁻²⁵ kg, g = 9.81 m/s² and the lattice period 266 nm are input numbers.

Exact checks:
* tight-binding band `E(k) = −2J cos(ka)`: the group velocity `(1/ħ) dE/dk = (2Ja/ħ) sin(ka)`
  (derivative checked with `HasDerivAt`);
* with `ħ dk/dt = −eF` the wave vector crosses the Brillouin zone `2π/a` in
  `T_B = 2πħ/(eFa) = h/(eFa)`;
* energy conservation in the band: `eF |Δx| ≤ W = 4J`, so the spatial amplitude is `4J/(eF)`;
* superlattice: `T_B` for d = 10 nm and F = 10⁶ V/m is between 0.413 and 0.414 ps (h, e exact);
* ⁸⁷Rb in a vertical 532 nm optical lattice: `h/(m g d)` between 1.759 and 1.760 ms.
-/

namespace WikiPhysics.BlochOscillations

open WikiPhysics Real

theorem group_velocity (J a k : ℝ) :
    HasDerivAt (fun q => -2 * J * Real.cos (q * a)) (2 * J * a * Real.sin (k * a)) k := by
  have h1 : HasDerivAt (fun q => q * a) a k := by
    simpa using (hasDerivAt_id k).mul_const a
  have h2 := (Real.hasDerivAt_cos (k * a)).comp k h1
  have h3 := h2.const_mul (-2 * J)
  convert h3 using 1
  ring

theorem bloch_period (hb e' F a : ℝ) (hhb : hb ≠ 0) (he : e' ≠ 0) (hF : F ≠ 0) (ha : a ≠ 0) :
    (2 * π / a) / (e' * F / hb) = 2 * π * hb / (e' * F * a) := by
  field_simp <;> ring

theorem amplitude (W e' F dx : ℝ) (hF : 0 < e' * F) (h : e' * F * |dx| ≤ W) :
    |dx| ≤ W / (e' * F) := by
  rw [le_div_iff₀ hF]; linarith

theorem superlattice_period :
    0.413e-12 < h / (e * 1e6 * 10e-9) ∧ h / (e * 1e6 * 10e-9) < 0.414e-12 := by
  unfold h e
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem rubidium_period :
    1.759e-3 < h / (1.4431609e-25 * 9.81 * 266e-9) ∧ h / (1.4431609e-25 * 9.81 * 266e-9) < 1.760e-3 := by
  unfold h
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

end WikiPhysics.BlochOscillations
