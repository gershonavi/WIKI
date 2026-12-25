import WikiPhysics.Basic

/-!
# Smoluchowski equation (משוואת סמולוחובסקי)

**No experimental axiom**: the equation's structural results are checked.

* `boltzmann_zero_flux`: for `P(x) = exp(−U(x)/kT)`, `P' + (U'/kT) P = 0`, i.e.
  the Boltzmann distribution carries zero probability current;
* `ou_mean`: `m(t) = x₀ e^{−t/τ}` satisfies `m' = −m/τ`;
* `ou_variance`: `σ²(t) = (kT/κ)(1 − e^{−2t/τ})` satisfies `(σ²)' = 2D − 2σ²/τ`
  with `D = kT/γ`, `τ = γ/κ`;
* `trap_numbers`: `τ = 8.388e-9/1e-6 = 8.388e-3 s`;
* `kramers_double_well`: `√(8·4) = 4√2` and the 10 kT prefactor is twice the 5 kT one.
-/

namespace WikiPhysics.SmoluchowskiEquation

theorem boltzmann_zero_flux (U : ℝ → ℝ) (U' kT x : ℝ) (hkT : kT ≠ 0) (hU : HasDerivAt U U' x) :
    HasDerivAt (fun y => Real.exp (-U y / kT)) (-(U' / kT) * Real.exp (-U x / kT)) x := by
  have h1 : HasDerivAt (fun y => -U y / kT) (-U' / kT) x := by
    have := (hU.neg).div_const kT
    simpa using this
  have h := h1.exp
  convert h using 1
  first | ring | (simp; ring) | simp

theorem ou_mean (x0 τ t : ℝ) (hτ : τ ≠ 0) :
    HasDerivAt (fun s => x0 * Real.exp (-s / τ)) (-(x0 * Real.exp (-t / τ)) / τ) t := by
  have h1 : HasDerivAt (fun s => -s / τ) (-1 / τ) t := by
    have := ((hasDerivAt_id' t).neg).div_const τ
    simpa using this
  have h := (h1.exp).const_mul x0
  convert h using 1
  first | (field_simp; ring) | field_simp | ring

theorem ou_variance (kT γ κ t : ℝ) (hγ : γ ≠ 0) (hκ : κ ≠ 0) :
    HasDerivAt (fun s => kT / κ * (1 - Real.exp (-2 * s / (γ / κ))))
      (2 * (kT / γ) - 2 * (kT / κ * (1 - Real.exp (-2 * t / (γ / κ)))) / (γ / κ)) t := by
  have h := ((((hasDerivAt_id' t).const_mul (-2)).div_const (γ / κ)).exp.const_sub 1).const_mul (kT / κ)
  convert h using 1
  first | (field_simp; ring) | field_simp | ring

theorem trap_numbers : (8.388e-9 : ℝ) / 1e-6 = 8.388e-3 := by norm_num

theorem kramers_double_well :
    Real.sqrt (8 * 4) = 4 * Real.sqrt 2 ∧ (Real.sqrt 32 * 10) / (Real.sqrt 32 * 5) = 2 := by
  constructor
  · rw [show (8 * 4 : ℝ) = 4 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  · have : Real.sqrt 32 ≠ 0 := by positivity
    first | (field_simp; norm_num) | field_simp | norm_num

end WikiPhysics.SmoluchowskiEquation
