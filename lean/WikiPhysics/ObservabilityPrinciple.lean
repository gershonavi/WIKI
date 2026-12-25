import WikiPhysics.Basic

/-!
# Observability principle (עקרון הנצפות)

**No experimental axiom.** The principle is methodological; the file checks the
arithmetic of the article's examples:
* Ritz combination principle with hydrogen terms `T_n = 1/n²` (units of the Rydberg
  constant): `(T₁ − T₂) + (T₂ − T₃) = T₁ − T₃`, i.e. Lyman-α + Balmer-α = Lyman-β
  (`3/4 + 5/36 = 8/9`);
* the frequency-combination rule behind Heisenberg's matrix multiplication:
  `ω_nk + ω_km = ω_nm` for `ω_nk = (E_n − E_k)/ħ`;
* the commutator diagonal of the oscillator matrices telescopes:
  `(n + 1) − n = 1`, so `(xp − px)_nn = iħ` for every `n`;
* Thomas–Reiche–Kuhn sum rule for the oscillator: `f_{n,n+1} + f_{n,n−1} = (n + 1) − n = 1`.
-/

namespace WikiPhysics.ObservabilityPrinciple

theorem ritz_hydrogen : (1 - 1 / 4 : ℚ) + (1 / 4 - 1 / 9) = 1 - 1 / 9 ∧
    (3 / 4 : ℚ) + 5 / 36 = 8 / 9 := by
  constructor <;> norm_num

theorem frequency_combination (En Ek Em ħ : ℝ) (hħ : ħ ≠ 0) :
    (En - Ek) / ħ + (Ek - Em) / ħ = (En - Em) / ħ := by
  field_simp
  ring

theorem commutator_diagonal (n : ℝ) : (n + 1) - n = 1 := by ring

theorem trk_sum_rule (n : ℝ) : (n + 1) + (-n) = 1 := by ring

end WikiPhysics.ObservabilityPrinciple
