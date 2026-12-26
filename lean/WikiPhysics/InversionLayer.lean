import WikiPhysics.Basic

/-!
# Inversion layer (שכבת היפוך)

No experimental axiom. Doping 10¹⁷ cm⁻³, ε_Si = 11.7, ε_ox = 3.9, oxide thickness 5 nm,
`2φ_F = 0.8334 V` (from `n_i = 10¹⁰ cm⁻³` at 300 K) and ε₀ = 8.8541878188 × 10⁻¹² are input numbers.

Exact checks:
* strong-inversion criterion: with `φ_F = (kT) ln(N_A/n_i)`, the surface electron density at
  `ψ_s = 2φ_F` is `(n_i²/N_A) exp(2φ_F/kT) = N_A`;
* maximum depletion width `W = √(2εε₀·2φ_F/(eN_A))` between 103 and 104 nm;
* depletion charge over oxide capacitance `eN_A W/C_ox` between 0.240 and 0.242 V (using W = 103.8 nm);
* inversion sheet density per volt of overdrive `C_ox/e` between 4.31 × 10¹⁶ and 4.32 × 10¹⁶ m⁻².
-/

namespace WikiPhysics.InversionLayer

open WikiPhysics Real

theorem strong_inversion (ni NA kT : ℝ) (hni : 0 < ni) (hNA : 0 < NA) (hkT : 0 < kT) :
    ni ^ 2 / NA * Real.exp (2 * (kT * Real.log (NA / ni)) / kT) = NA := by
  have hkT' : kT ≠ 0 := hkT.ne'
  have h1 : 2 * (kT * Real.log (NA / ni)) / kT = Real.log ((NA / ni) ^ 2) := by
    rw [Real.log_pow]; push_cast; field_simp <;> ring
  rw [h1, Real.exp_log (by positivity)]
  have hni' : ni ≠ 0 := hni.ne'
  have hNA' : NA ≠ 0 := hNA.ne'
  field_simp <;> ring

theorem depletion_width :
    103e-9 < Real.sqrt (2 * 11.7 * 8.8541878188e-12 * 0.8334 / (e * 1e23)) ∧
      Real.sqrt (2 * 11.7 * 8.8541878188e-12 * 0.8334 / (e * 1e23)) < 104e-9 := by
  unfold e
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem charge_over_cox :
    0.240 * (3.9 * 8.8541878188e-12 / 5e-9) < e * 1e23 * 103.8e-9 ∧
      e * 1e23 * 103.8e-9 < 0.242 * (3.9 * 8.8541878188e-12 / 5e-9) := by
  unfold e; constructor <;> norm_num

theorem inversion_density :
    4.31e16 * e < 3.9 * 8.8541878188e-12 / 5e-9 ∧ 3.9 * 8.8541878188e-12 / 5e-9 < 4.32e16 * e := by
  unfold e; constructor <;> norm_num

end WikiPhysics.InversionLayer
