import WikiPhysics.Basic

/-!
# Causal structure (מבנה סיבתי)

**No experimental axiom.** Causal structure is a geometric notion; the article's examples are
exact. Checks (units `c = 1`, 1+1 Minkowski space with `s² = Δt² − Δx²`):
* a Lorentz boost `(t, x) ↦ (γ(t − v x), γ(x − v t))` with `γ²(1 − v²) = 1` preserves `s²`,
  so the timelike / null / spacelike classification is boost invariant;
* chronological precedence (`|Δx| < Δt`) is transitive;
* horismos is not transitive: `p = (0,0)`, `q = (1,1)`, `r = (2,0)` in `(t, x)` have `p→q` and
  `q→r` null but `p→r` timelike;
* a conformal factor `Ω² > 0` preserves the sign of `g(v, v)`;
* causal diamonds: in 1+1 dimensions the diamond of proper time `τ` has area `τ²/2`; in 3+1
  dimensions a light cone of height `h` has four-volume `∫₀ʰ (4/3)π t³ dt = π h⁴/3`, so the
  diamond has volume `2 π (τ/2)⁴ / 3 = π τ⁴/24`;
* Penrose compactification: `arctan` maps `ℝ` into `(−π/2, π/2)`.
-/

namespace WikiPhysics.CausalStructure

open Real

theorem boost_invariant (t x v γ : ℝ) (hγ : γ ^ 2 * (1 - v ^ 2) = 1) :
    (γ * (t - v * x)) ^ 2 - (γ * (x - v * t)) ^ 2 = t ^ 2 - x ^ 2 := by
  have : (γ * (t - v * x)) ^ 2 - (γ * (x - v * t)) ^ 2 = γ ^ 2 * (1 - v ^ 2) * (t ^ 2 - x ^ 2) := by ring
  rw [this, hγ, one_mul]

theorem chronological_transitive (t1 x1 t2 x2 t3 x3 : ℝ) (h12 : |x2 - x1| < t2 - t1)
    (h23 : |x3 - x2| < t3 - t2) : |x3 - x1| < t3 - t1 := by
  have := abs_sub_le x3 x2 x1; linarith

theorem horismos_not_transitive :
    ((1:ℝ) - 0) ^ 2 - (1 - 0) ^ 2 = 0 ∧ ((2:ℝ) - 1) ^ 2 - (0 - 1) ^ 2 = 0 ∧
      0 < ((2:ℝ) - 0) ^ 2 - (0 - 0) ^ 2 := by norm_num

theorem conformal_sign (Ω2 q : ℝ) (hΩ : 0 < Ω2) :
    (0 < Ω2 * q ↔ 0 < q) ∧ (Ω2 * q = 0 ↔ q = 0) ∧ (Ω2 * q < 0 ↔ q < 0) := by
  refine ⟨⟨fun h => ?_, fun h => mul_pos hΩ h⟩, ⟨fun h => ?_, fun h => by rw [h, mul_zero]⟩,
    ⟨fun h => ?_, fun h => mul_neg_of_pos_of_neg hΩ h⟩⟩
  · by_contra hq; push_neg at hq; nlinarith
  · rcases mul_eq_zero.mp h with h1 | h1
    · linarith
    · exact h1
  · by_contra hq; push_neg at hq; nlinarith

theorem diamond_2d (τ : ℝ) : 2 * (τ / 2 * (τ / 2)) = τ ^ 2 / 2 := by ring

theorem cone_4d (h : ℝ) : ∫ t in (0:ℝ)..h, 4 / 3 * π * t ^ 3 = π * h ^ 4 / 3 := by
  rw [intervalIntegral.integral_const_mul, integral_pow]; ring

theorem diamond_4d (τ : ℝ) : 2 * (π * (τ / 2) ^ 4 / 3) = π * τ ^ 4 / 24 := by ring

theorem penrose_bounded (x : ℝ) : -(π / 2) < Real.arctan x ∧ Real.arctan x < π / 2 :=
  ⟨Real.neg_pi_div_two_lt_arctan x, Real.arctan_lt_pi_div_two x⟩

end WikiPhysics.CausalStructure
