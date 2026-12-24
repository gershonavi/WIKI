import WikiPhysics.Basic

/-!
# Bargmann–Wigner equations — counting components (exact, no experiment)

No measurement tests these equations directly, so this file has **no experimental axiom**;
it checks the counting statements used in the article.

* `components_total`: a rank-2j field of 4-component Dirac indices has 4^{2j} components
  (16 for j = 1, 64 for j = 3/2, 256 for j = 2).
* `components_symmetric`: a totally symmetric rank-n field with indices in {1,…,4} has
  C(n + 3, 3) components: 4, 10, 20, 35 for n = 1, 2, 3, 4.
* `spin1_decomposition`: for j = 1, (½,0)⊕(0,½) squared has dimension 16 = 10 + 6, the
  symmetric part (1,0)⊕(0,1)⊕(½,½) has 3 + 3 + 4 = 10 components (F_{μν} and A_μ), and the
  antisymmetric part 2(0,0)⊕(½,½) has 1 + 1 + 4 = 6.
* `physical_states`: per momentum the solutions have 2(2j + 1) components: 4 for j = ½,
  6 for j = 1, 10 for j = 2 (positive- and negative-frequency, 2j + 1 spin states each).
* `rho_energy`: E² = p²c² + m²c⁴ with p = 1 GeV/c and m = 0.775 GeV/c² gives E² = 1.600625 GeV².
-/

namespace WikiPhysics.BargmannWigner

theorem components_total : 4 ^ 2 = 16 ∧ 4 ^ 3 = 64 ∧ 4 ^ 4 = 256 := by decide

theorem components_symmetric :
    Nat.choose 4 3 = 4 ∧ Nat.choose 5 3 = 10 ∧ Nat.choose 6 3 = 20 ∧ Nat.choose 7 3 = 35 := by
  decide

theorem spin1_decomposition :
    (2 + 2) * (2 + 2) = 16 ∧ 3 + 3 + 4 = 10 ∧ 1 + 1 + 4 = 6 ∧ 10 + 6 = 16 := by decide

theorem physical_states : 2 * (2 * 1 + 1) = 6 ∧ 2 * (2 * 2 + 1) = 10 ∧ (2 : ℚ) * (2 * (1 / 2) + 1) = 4 := by
  refine ⟨by decide, by decide, by norm_num⟩

theorem rho_energy : (1 : ℝ) ^ 2 + 0.775 ^ 2 = 1.600625 := by norm_num

end WikiPhysics.BargmannWigner
