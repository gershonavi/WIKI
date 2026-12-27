import WikiPhysics.Basic

/-!
# Composite particle (חלקיק מורכב)

Checks of the derivations and worked numbers in the article.

Exact statements:
* `proton_moment`: spin 1 ⊗ 1/2 weights 2/3 and 1/3 give `μ_p = (4/3)μ_u - (1/3)μ_d`;
* `moment_ratio`: with `μ_u = -2 μ_d` the ratio `μ_n/μ_p` is `-2/3`;
* `exchange_sign`: exchanging two composites of `N` fermions gives `(-1)^N`: `+1` for `N` even, `-1` for `N` odd;
* `helium4_boson`, `helium3_fermion`.

Numbers: confinement energies of the atom and of a nucleon in 2 fm, helium-4 mass defect,
binding fractions, quark-mass fraction of the proton, form factor at `q = 1/fm`.

Experiment (one axiom):
* `ratio_np` with `ratio_np_bar`: measured `μ_n/μ_p = -0.68498` (from memory). The measurement is precise to better than
  a part per million; the bar `±0.03` is **ours** and expresses the accuracy expected from the simple quark model.
* `quark_model_within_error_bar`: `-2/3` is inside; `pointlike_outside_error_bar`: a point-like neutral neutron (Dirac
  moment zero) is excluded.

Not checked here: the Clebsch–Gordan weights, the expansion of the form factor, thermal factors.
-/

namespace WikiPhysics.CompositeParticle

noncomputable section

theorem proton_moment (u d : ℝ) : 2 / 3 * (2 * u - d) + 1 / 3 * d = 4 / 3 * u - 1 / 3 * d := by ring

theorem moment_ratio (u d : ℝ) (hd : d ≠ 0) (h : u = -2 * d) :
    (4 / 3 * d - 1 / 3 * u) / (4 / 3 * u - 1 / 3 * d) = -(2 / 3) := by
  have e1 : 4 / 3 * d - 1 / 3 * u = 2 * d := by rw [h]; ring
  have e2 : 4 / 3 * u - 1 / 3 * d = -3 * d := by rw [h]; ring
  rw [e1, e2, div_eq_iff (mul_ne_zero (by norm_num) hd)]
  ring

theorem exchange_sign (N : ℕ) :
    (Even N → ((-1 : ℤ)) ^ N = 1) ∧ (Odd N → ((-1 : ℤ)) ^ N = -1) :=
  ⟨fun h => h.neg_one_pow, fun h => h.neg_one_pow⟩

theorem helium4_boson : ((-1 : ℤ)) ^ (2 + 2 + 2) = 1 := by norm_num
theorem helium3_fermion : ((-1 : ℤ)) ^ (2 + 1 + 2) = -1 := by norm_num

/-! ## Numbers -/

theorem atom_energy : (13.6 : ℝ) < (1973.27 / 0.529177) ^ 2 / (2 * 510999) ∧
    ((1973.27 / 0.529177) ^ 2 / (2 * 510999) : ℝ) < 13.61 := by norm_num

theorem nucleon_energy : (5.18 : ℝ) < (197.327 / 2) ^ 2 / (2 * 939) ∧
    ((197.327 / 2) ^ 2 / (2 * 939) : ℝ) < 5.19 := by norm_num

theorem helium_defect : (28.2 : ℝ) < 2 * 938.272 + 2 * 939.565 - 3727.379 ∧
    (2 * 938.272 + 2 * 939.565 - 3727.379 : ℝ) < 28.3 ∧
    (0.0075 : ℝ) < 28.296 / (2 * 938.272 + 2 * 939.565) ∧
    (28.296 / (2 * 938.272 + 2 * 939.565) : ℝ) < 0.0076 := by norm_num

theorem deuteron_iron : (0.00118 : ℝ) < 2.2246 / (938.272 + 939.565) ∧
    (2.2246 / (938.272 + 939.565) : ℝ) < 0.00119 ∧
    (0.0093 : ℝ) < 492.26 / (26 * 938.272 + 30 * 939.565) ∧
    (492.26 / (26 * 938.272 + 30 * 939.565) : ℝ) < 0.0094 := by norm_num

theorem quark_mass_share : ((2 * 2.2 + 4.7) / 938.272 : ℝ) < 0.01 := by norm_num

theorem form_factor : (0.882 : ℝ) < 1 - 0.84 ^ 2 / 6 ∧ (1 - 0.84 ^ 2 / 6 : ℝ) < 0.883 ∧
    (0.778 : ℝ) < (1 - 0.84 ^ 2 / 6) ^ 2 ∧ ((1 - 0.84 ^ 2 / 6) ^ 2 : ℝ) < 0.779 := by norm_num

/-! ## Magnetic moments -/

axiom ratio_np : ℝ
axiom ratio_np_bar : (pm (-0.68498) 0.03).mem ratio_np

theorem quark_model_within_error_bar : (pm (-0.68498) 0.03).mem (-(2 / 3)) := by
  constructor
  · show (-0.68498 - 0.03 : ℝ) ≤ -(2 / 3); norm_num
  · show (-(2 / 3) : ℝ) ≤ -0.68498 + 0.03; norm_num

theorem pointlike_outside_error_bar : ratio_np < 0 := by
  have h : ratio_np ≤ (-0.68498 + 0.03 : ℝ) := ratio_np_bar.2
  linarith

end

end WikiPhysics.CompositeParticle
