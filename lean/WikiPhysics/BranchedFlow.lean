import WikiPhysics.Basic

/-!
# Branched flow (זרימה מסועפת)

**No experimental axiom**: the experiments (2DEG imaging, light in soap films,
tsunami simulations) show the branch pattern but do not report a single number
with an error bar that the scaling theory predicts. The coefficient 4.2 of the
mean caustic distance comes from our own simulation and is not formalised.

Checks:
* `riccati_from_deviation`: with `u = J'/J`, `u' = J''/J − (J'/J)²`, so
  `J'' = −ξ J` gives `u' = −u² − ξ` (algebraic form, `J ≠ 0`);
* `rescaled_riccati`: with `x = a s`, `u = w/a`, the equation
  `a⁻² w' = −(w/a)² − ξ` is `w' = −w² − a² ξ`;
* `noise_rescaling`: `a⁴ D / a = a³ D`, and with `a = D^(−1/3)`, `a³ D = 1`;
* `caustic_length`: `(ε²/ℓ³)^(−1/3) = ℓ · ε^(−2/3)` for `ε, ℓ > 0`;
* the worked example: `0.05^(−2) = 400` and `400 · 50 nm = 20 μm`.
-/

namespace WikiPhysics.BranchedFlow

open WikiPhysics

theorem riccati_from_deviation (J J' J'' ξ : ℝ) (hJ : J ≠ 0) (h : J'' = -ξ * J) :
    J'' / J - (J' / J) ^ 2 = -(J' / J) ^ 2 - ξ := by
  rw [h]; field_simp

theorem rescaled_riccati (a w w' ξ : ℝ) (ha : a ≠ 0)
    (h : w' / a ^ 2 = -(w / a) ^ 2 - ξ) : w' = -w ^ 2 - a ^ 2 * ξ := by
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have := congrArg (fun t => t * a ^ 2) h
  simp only at this
  rw [div_mul_cancel₀ _ ha2] at this
  rw [this, div_pow]; field_simp

theorem noise_rescaling (a D : ℝ) (ha : a ≠ 0) : a ^ 4 * D / a = a ^ 3 * D := by
  field_simp; ring

theorem noise_unit (D : ℝ) (hD : 0 < D) : (D ^ (-(1/3:ℝ))) ^ (3:ℕ) * D = 1 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hD)]
  norm_num
  rw [Real.rpow_neg_one]; field_simp

theorem caustic_length (ε ℓ : ℝ) (hε : 0 < ε) (hℓ : 0 < ℓ) :
    (ε ^ 2 / ℓ ^ 3) ^ (-(1/3:ℝ)) = ℓ * ε ^ (-(2/3:ℝ)) := by
  rw [Real.div_rpow (by positivity) (by positivity)]
  rw [← Real.rpow_natCast ε 2, ← Real.rpow_natCast ℓ 3,
    ← Real.rpow_mul (le_of_lt hε), ← Real.rpow_mul (le_of_lt hℓ)]
  norm_num
  rw [Real.rpow_neg_one]; field_simp

theorem example_numbers : (0.05:ℝ) ^ (-2:ℤ) = 400 ∧ (400:ℝ) * 50e-9 = 20e-6 := by
  constructor <;> norm_num

end WikiPhysics.BranchedFlow
