import Mathlib

/-!
# Autoionizing state — Fano line shape

No experimental axiom: the He 2s2p resonance parameters (E_r = 60.147 eV,
Γ = 37 meV, q = -2.75) are literature values used as inputs. The file checks the
algebra of the Fano profile and the article's arithmetic.
-/

namespace WikiPhysics.AutoionizingState

/-- Fano profile (normalized): `F(ε) = (q + ε)² / (1 + ε²)`. -/
noncomputable def fano (q ε : ℝ) : ℝ := (q + ε) ^ 2 / (1 + ε ^ 2)

/-- The profile vanishes at `ε = -q` (window / transmission minimum). -/
theorem fano_zero (q : ℝ) : fano q (-q) = 0 := by
  unfold fano; simp

/-- Its maximum value `1 + q²` is reached at `ε = 1/q`. -/
theorem fano_at_max (q : ℝ) (hq : q ≠ 0) : fano q (1 / q) = 1 + q ^ 2 := by
  unfold fano
  have h1 : (1:ℝ) + (1 / q) ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- `1 + q²` is an upper bound: `(q + ε)² ≤ (1 + q²)(1 + ε²)` (Cauchy–Schwarz). -/
theorem fano_le (q ε : ℝ) : fano q ε ≤ 1 + q ^ 2 := by
  unfold fano
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (q * ε - 1)]

/-- He 2s2p: `1 + q² = 8.5625` for q = -2.75. -/
theorem he_peak : (1:ℝ) + (-(11/4)) ^ 2 = 137 / 16 := by norm_num

/-- Lifetime `τ = ħ/Γ` for Γ = 37 meV: between 1.77e-14 and 1.79e-14 s. -/
theorem he_lifetime : (1.77e-14:ℝ) < 6.582119569e-16 / 0.037 ∧
    (6.582119569e-16:ℝ) / 0.037 < 1.79e-14 := by
  constructor <;> norm_num

/-- Hydrogenic estimate without electron repulsion: both electrons in n = 2 around
Z = 2 have energy `-2 · 4 · 13.6057/4 = -27.2114` eV. -/
theorem hydrogenic_n2 : -(2:ℝ) * (4 * 13.6057 / 4) = -27.2114 := by norm_num

end WikiPhysics.AutoionizingState
