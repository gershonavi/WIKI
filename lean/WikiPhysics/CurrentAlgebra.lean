import WikiPhysics.Basic

/-!
# Current algebra (אלגברת זרמים)

* **Chiral split** (SU(2) case, abstract operators in a complex algebra): from
  `[V₁,V₂]=iV₃`, `[V₁,A₂]=iA₃`, `[A₁,V₂]=iA₃`, `[A₁,A₂]=iV₃` follow `[L₁,L₂]=iL₃`, `[L₁,R₂]=0`
  for `L=(V−A)/2`, `R=(V+A)/2`.
* **Matrices**: `[σ₊, σ₋] = σ₃`, the 2×2 matrix behind `[J₊,J₋] = 2J₃`.
* **Schwinger's double commutator**: `[Q,[H,Q]] = 2QHQ − Q²H − HQ²` in any ring.
* **Dirac sea count**: exactly `m` modes `r = −j − ½` can be raised by `m` above zero.
* **Sugawara**: central charges `k dim/(k+h)`.
* Goldberger–Treiman, the delta estimate of the Adler–Weisberger integral, ππ scattering lengths.

**Experimental axioms** (values from memory): NA48/2 ππ scattering lengths,
`m a₀⁰ = 0.221 ± 0.006`, `m a₀² = −0.043 ± 0.005` (statistical and systematic errors combined in
quadrature by us from the published ones). `a2_within_error_bar`: the leading-order prediction for
isospin 2 lies inside; `a0_outside_error_bar`: for isospin 0 it lies outside, as stated in the text.
Not checked: PCAC, the Adler–Weisberger derivation, the fermionic anticommutators.
-/

namespace WikiPhysics.CurrentAlgebra

open Real

noncomputable section

section chiral
variable {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]

theorem left_left (V1 V2 V3 A1 A2 A3 : 𝒜)
    (hVV : V1 * V2 - V2 * V1 = Complex.I • V3) (hVA : V1 * A2 - A2 * V1 = Complex.I • A3)
    (hAV : A1 * V2 - V2 * A1 = Complex.I • A3) (hAA : A1 * A2 - A2 * A1 = Complex.I • V3) :
    (V1 - A1) * (V2 - A2) - (V2 - A2) * (V1 - A1) = (2 : ℂ) • (Complex.I • (V3 - A3)) := by
  have : (V1 - A1) * (V2 - A2) - (V2 - A2) * (V1 - A1) =
      (V1 * V2 - V2 * V1) - (V1 * A2 - A2 * V1) - (A1 * V2 - V2 * A1) + (A1 * A2 - A2 * A1) := by
    noncomm_ring
  rw [this, hVV, hVA, hAV, hAA, two_smul, smul_sub]; abel

theorem left_right (V1 V2 V3 A1 A2 A3 : 𝒜)
    (hVV : V1 * V2 - V2 * V1 = Complex.I • V3) (hVA : V1 * A2 - A2 * V1 = Complex.I • A3)
    (hAV : A1 * V2 - V2 * A1 = Complex.I • A3) (hAA : A1 * A2 - A2 * A1 = Complex.I • V3) :
    (V1 - A1) * (V2 + A2) - (V2 + A2) * (V1 - A1) = 0 := by
  have : (V1 - A1) * (V2 + A2) - (V2 + A2) * (V1 - A1) =
      (V1 * V2 - V2 * V1) + (V1 * A2 - A2 * V1) - (A1 * V2 - V2 * A1) - (A1 * A2 - A2 * A1) := by
    noncomm_ring
  rw [this, hVV, hVA, hAV, hAA]; abel

/-- the double commutator; on a state killed by `H` only `2QHQ` survives -/
theorem double_commutator (Q H : 𝒜) :
    Q * (H * Q - Q * H) - (H * Q - Q * H) * Q = Q * H * Q + Q * H * Q - Q * Q * H - H * Q * Q := by
  noncomm_ring
end chiral

theorem sigma_pm : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ) * !![0, 0; 1, 0]
    - !![0, 0; 1, 0] * !![0, 1; 0, 0] = !![1, 0; 0, -1] := by decide

/-- occupied modes `r = −j − ½` (`j = 0, 1, …`) with `r + m > 0`: exactly `m` of them -/
theorem sea_count (m : ℕ) (j : ℕ) : (0 : ℝ) < -(j : ℝ) - 1 / 2 + m ↔ j ∈ Finset.range m := by
  rw [Finset.mem_range]
  constructor
  · intro h
    have : (j : ℝ) < m := by linarith
    exact_mod_cast this
  · intro h
    have : (j : ℝ) + 1 ≤ m := by exact_mod_cast h
    linarith
theorem sea_card (m : ℕ) : (Finset.range m).card = m := Finset.card_range m

/-! ## Sugawara central charge -/

def cSug (k d g : ℚ) : ℚ := k * d / (k + g)
theorem su2_1 : cSug 1 3 2 = 1 := by norm_num [cSug]
theorem su2_2 : cSug 2 3 2 = 3 / 2 := by norm_num [cSug]
theorem suN_1 (N : ℚ) (h : N + 1 ≠ 0) : cSug 1 (N ^ 2 - 1) N = N - 1 := by
  unfold cSug
  rw [div_eq_iff (by rwa [add_comm])]; ring
theorem weight_half : ((1 / 2 : ℚ) * (1 / 2 + 1)) / (1 + 2) = 1 / 4 := by norm_num

/-! ## Numbers -/

theorem goldberger_treiman : |(1.2756 : ℝ) * 938.9 / 92.2 - 12.99| < 0.01 := by
  rw [abs_lt]; constructor <;> norm_num

/-- delta-resonance estimate of `g_A²` -/
theorem delta_estimate : 2.1 < 1 + 2 * 0.218 * 8.8 / π ∧ 1 + 2 * 0.218 * 8.8 / π < 2.3 := by
  have h1 := Real.pi_gt_d4; have h2 := Real.pi_lt_d4
  norm_num at h1 h2
  constructor
  · have : 1.1 < 2 * 0.218 * 8.8 / π := by rw [lt_div_iff₀ Real.pi_pos]; norm_num; linarith
    linarith
  · have : 2 * 0.218 * 8.8 / π < 1.3 := by rw [div_lt_iff₀ Real.pi_pos]; norm_num; linarith
    linarith

def a0 : ℝ := 7 * (139.57 / 92.2) ^ 2 / (32 * π)
def a2 : ℝ := -(139.57 / 92.2) ^ 2 / (16 * π)

theorem a0_value : 0.159 < a0 ∧ a0 < 0.161 := by
  have h1 := Real.pi_gt_d4; have h2 := Real.pi_lt_d4
  norm_num at h1 h2
  have hp : 0 < 32 * π := by linarith
  unfold a0; constructor
  · rw [lt_div_iff₀ hp]; norm_num; linarith
  · rw [div_lt_iff₀ hp]; norm_num; linarith
theorem a2_value : -0.0460 < a2 ∧ a2 < -0.0450 := by
  have h1 := Real.pi_gt_d4; have h2 := Real.pi_lt_d4
  norm_num at h1 h2
  have hp : 0 < 16 * π := by linarith
  unfold a2; constructor
  · rw [lt_div_iff₀ hp]; norm_num; linarith
  · rw [div_lt_iff₀ hp]; norm_num; linarith

axiom a0_exp : ℝ
axiom a0_exp_bar : (pm 0.221 0.006).mem a0_exp
axiom a2_exp : ℝ
axiom a2_exp_bar : (pm (-0.043) 0.005).mem a2_exp

theorem a2_within_error_bar : (pm (-0.043) 0.005).mem a2 := by
  obtain ⟨a, b⟩ := a2_value
  constructor <;> norm_num at a b ⊢ <;> linarith
theorem a0_outside_error_bar : a0 < a0_exp := by
  have h := a0_exp_bar.1
  have := a0_value.2
  norm_num at h this ⊢; linarith

end

end WikiPhysics.CurrentAlgebra
