import WikiPhysics.Basic

/-!
# Pervez Hoodbhoy — the Bjorken sum rule

* Experimental axiom: |g_A/g_V| from the Bjorken sum rule in polarized deep-inelastic scattering,
  1.22 ± 0.05 (stat) ± 0.10 (syst) (COMPASS, Phys. Lett. B 753, 18 (2016)); combined ±0.112.
* Theory: QCD's Bjorken sum rule equates it with the neutron β-decay value 1.2754 — inside.
* Excluded: the non-relativistic SU(6) quark model g_A = 5/3 (and, marginally, a free quark g_A = 1).
* Worked identities: SU(6) Δu = 4/3, Δd = −1/3; the naive Gottfried sum 1/3; uranium needed per kiloton.
-/

namespace WikiPhysics.PervezHoodbhoy

axiom gA : ℝ
axiom gA_measured : (pm 1.22 0.112).mem gA

theorem combined_error : (0.111 : ℝ) ^ 2 < 0.05 ^ 2 + 0.10 ^ 2 ∧ (0.05 : ℝ) ^ 2 + 0.10 ^ 2 < 0.112 ^ 2 := by
  constructor <;> norm_num

theorem bjorken_within_error_bar : (pm 1.22 0.112).mem 1.2754 := by constructor <;> norm_num

theorem su6_excluded : ¬ (pm 1.22 0.112).mem (5 / 3) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem free_quark_excluded : ¬ (pm 1.22 0.112).mem 1 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- SU(6): Δu = 4/3, Δd = −1/3, g_A = Δu − Δd = 5/3, Δu + Δd = 1. -/
theorem su6 : (5 / 3 - 1 / 3 : ℝ) - (1 / 3 - 2 / 3) = 5 / 3 ∧ (5 / 3 - 1 / 3 : ℝ) + (1 / 3 - 2 / 3) = 1 := by
  constructor <;> norm_num

/-- Naive Gottfried sum: (1/3)(2 − 1) = 1/3; NMC 0.235 ± 0.026 lies 3.8σ below. -/
theorem gottfried : (1 / 3 : ℝ) * (2 - 1) = 1 / 3 ∧ (3.7 : ℝ) < (1 / 3 - 0.235) / 0.026 := by
  constructor <;> norm_num

/-- 1 kt TNT = 4.184 × 10¹² J at 200 MeV per fission: ≈ 51 g of ²³⁵U. -/
theorem fission_yield : (50.9 : ℝ) < 4.184e12 / (200 * 1.602176634e-13) * 235.0439 * 1.66054e-27 * 1000 ∧
    (4.184e12 / (200 * 1.602176634e-13) * 235.0439 * 1.66054e-27 * 1000 : ℝ) < 51.0 := by
  constructor <;> norm_num

end WikiPhysics.PervezHoodbhoy
