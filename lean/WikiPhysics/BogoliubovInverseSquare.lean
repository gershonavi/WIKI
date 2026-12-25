import WikiPhysics.Basic

/-!
# Bogoliubov 1/q² theorem (משפט 1/q² של בוגוליובוב)

**No experimental axiom**: the derivation from Bogoliubov's inequality and the
Hohenberg dimension count are checked.

* `bound_from_inequality`: `(β/2)·N₀(2n+1)·(N ħ²k²/m) ≥ N₀²` with positive
  quantities implies `n + 1/2 ≥ (N₀/N)·m/(β ħ² k²)`;
* `helium_scale`: `m k_B T/ħ² ∈ (8.25e18, 8.26e18) m⁻²` for He-4 at 1 K;
* `two_d_log`: the 2D integral `∫_{a}^{b} dk/k = ln(b/a)` (as `log b − log a`)
  grows without bound: for any `M` there is `L` with `log L > M`.
-/

namespace WikiPhysics.BogoliubovInverseSquare

theorem bound_from_inequality (β N0 N n hb k m : ℝ) (hβ : 0 < β) (hN0 : 0 < N0) (hN : 0 < N)
    (hh : 0 < hb) (hk : 0 < k) (hm : 0 < m)
    (h : β / 2 * (N0 * (2 * n + 1)) * (N * hb ^ 2 * k ^ 2 / m) ≥ N0 ^ 2) :
    n + 1 / 2 ≥ N0 / N * (m / (β * hb ^ 2 * k ^ 2)) := by
  have hD : 0 < β * hb ^ 2 * k ^ 2 := by positivity
  have hX : 0 < N * β * hb ^ 2 * k ^ 2 := by positivity
  rw [ge_iff_le, ← sub_nonneg]
  have e : n + 1 / 2 - N0 / N * (m / (β * hb ^ 2 * k ^ 2)) =
      (β / 2 * (N0 * (2 * n + 1)) * (N * hb ^ 2 * k ^ 2 / m) - N0 ^ 2) * m / (N0 * (N * β * hb ^ 2 * k ^ 2)) := by
    first | (field_simp; ring) | field_simp
  rw [e]
  apply div_nonneg
  · apply mul_nonneg (by linarith) hm.le
  · positivity

theorem helium_scale :
    8.25e18 < (6.6464731e-27 : ℝ) * 1.380649e-23 * 1 / (1.054571817e-34) ^ 2 ∧
    (6.6464731e-27 : ℝ) * 1.380649e-23 * 1 / (1.054571817e-34) ^ 2 < 8.26e18 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem two_d_log (M : ℝ) : ∃ L : ℝ, 0 < L ∧ M < Real.log L :=
  ⟨Real.exp (M + 1), Real.exp_pos _, by rw [Real.log_exp]; linarith⟩

end WikiPhysics.BogoliubovInverseSquare
