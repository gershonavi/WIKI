import Mathlib

/-!
# Lorentzian manifold — יריעה לורנצית

Checks of the algebra and worked numbers in the article (signature (−,+), c = 1).

* `classify`: g(v,v) = −t² + x² is −2 for (t,x) = (1.5, 0.5) (timelike), 0 for (1.2, 1.2) (null) and
  2.2 for (0.6, 1.6) (spacelike).
* `boost_invariant`: if γ²(1 − v²) = 1 then (γ(t − vx))² − (γ(x − vt))² = t² − x².
* `reverse_cs_identity`, `reverse_cauchy_schwarz`: (a₀b₀ − a₁b₁)² − (a₀² − a₁²)(b₀² − b₁²) = (a₀b₁ − a₁b₀)²,
  hence the reverse Cauchy–Schwarz inequality for vectors in 1+1 dimensions.
* `twin_paradox`: 5·√(1 − 0.8²) = 3 years per leg, 6 < 10 in total.
* `reverse_triangle_example`: τ(5,3) = τ(5,−3) = 4 and τ(10,0) = 10 ≥ 4 + 4.
* `reflection_metric`: for a unit vector V = (c, s) the metric δ − 2VVᵀ has determinant −1 and
  g(V,V) = −1, i.e. it is Lorentzian with V timelike.
* `two_by_two_example`: [[−1, ½], [½, 1]] has determinant −5/4 < 0, and λ = ±√(5/4) are its eigenvalues.
* `schwarzschild_block`: g_tt·g_rr = −(1 − u)/(1 − u) = −1 for every u = r_s/r ≠ 1, so the (t,r) block has
  one negative and one positive eigenvalue both outside and inside the horizon; at r = 2r_s the
  components are −1/2 and 2.
* `euler_characteristics`: V − E + F = 4 − 6 + 4 = 2 for the tetrahedron (sphere) and 1 − 2 + 1 = 0 for the
  one-square torus.
* `conformal_null`: Ω ≠ 0 ⇒ (Ω²q = 0 ↔ q = 0): conformal rescaling keeps the light cones.

Pure mathematics: there is no experimental axiom.
-/

namespace WikiPhysics.LorentzianManifold

noncomputable section

def q (t x : ℝ) : ℝ := -t ^ 2 + x ^ 2

theorem classify : q 1.5 0.5 = -2 ∧ q 1.2 1.2 = 0 ∧ q 0.6 1.6 = 2.2 := by
  unfold q; refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem boost_invariant (γ v t x : ℝ) (hγ : γ ^ 2 * (1 - v ^ 2) = 1) :
    (γ * (t - v * x)) ^ 2 - (γ * (x - v * t)) ^ 2 = t ^ 2 - x ^ 2 := by
  have : (γ * (t - v * x)) ^ 2 - (γ * (x - v * t)) ^ 2 = γ ^ 2 * (1 - v ^ 2) * (t ^ 2 - x ^ 2) := by ring
  rw [this, hγ, one_mul]

theorem reverse_cs_identity (a0 a1 b0 b1 : ℝ) :
    (a0 * b0 - a1 * b1) ^ 2 - (a0 ^ 2 - a1 ^ 2) * (b0 ^ 2 - b1 ^ 2) = (a0 * b1 - a1 * b0) ^ 2 := by
  ring

theorem reverse_cauchy_schwarz (a0 a1 b0 b1 : ℝ) :
    (a0 ^ 2 - a1 ^ 2) * (b0 ^ 2 - b1 ^ 2) ≤ (a0 * b0 - a1 * b1) ^ 2 := by
  have h := reverse_cs_identity a0 a1 b0 b1
  nlinarith [sq_nonneg (a0 * b1 - a1 * b0)]

theorem twin_paradox : 5 * Real.sqrt (1 - 0.8 ^ 2) = 3 ∧ (2 : ℝ) * 3 < 10 := by
  have h : Real.sqrt (1 - 0.8 ^ 2) = 0.6 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num
  rw [h]; constructor <;> norm_num

theorem reverse_triangle_example :
    Real.sqrt (5 ^ 2 - 3 ^ 2) = 4 ∧ Real.sqrt (5 ^ 2 - (-3) ^ 2) = 4 ∧ Real.sqrt (10 ^ 2 - 0 ^ 2) = 10 ∧
      (4 : ℝ) + 4 ≤ 10 := by
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num
  · rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num
  · rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num

theorem reflection_metric (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    (1 - 2 * c ^ 2) * (1 - 2 * s ^ 2) - (-2 * c * s) * (-2 * c * s) = -1 ∧
      (1 - 2 * c ^ 2) * c ^ 2 + 2 * (-2 * c * s) * c * s + (1 - 2 * s ^ 2) * s ^ 2 = -1 := by
  constructor
  · have : (1 - 2 * c ^ 2) * (1 - 2 * s ^ 2) - (-2 * c * s) * (-2 * c * s) = 1 - 2 * (c ^ 2 + s ^ 2) := by
      ring
    rw [this, h]; norm_num
  · have : (1 - 2 * c ^ 2) * c ^ 2 + 2 * (-2 * c * s) * c * s + (1 - 2 * s ^ 2) * s ^ 2 =
        (c ^ 2 + s ^ 2) - 2 * (c ^ 2 + s ^ 2) ^ 2 := by ring
    rw [this, h]; norm_num

theorem two_by_two_example :
    (-1 : ℝ) * 1 - (1 / 2) * (1 / 2) = -5 / 4 ∧
      ∀ l : ℝ, l ^ 2 = 5 / 4 → (-1 - l) * (1 - l) - (1 / 2) * (1 / 2) = 0 := by
  refine ⟨by norm_num, ?_⟩
  intro l hl
  nlinarith [hl]

theorem schwarzschild_block (u : ℝ) (hu : u ≠ 1) : (-(1 - u)) * (1 / (1 - u)) = -1 := by
  have : (1 - u) ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
  first | (rw [neg_mul, mul_one_div_cancel this]) | (field_simp; ring) | field_simp

theorem schwarzschild_2rs : -(1 - (1 : ℝ) / 2) = -1 / 2 ∧ 1 / (1 - (1 : ℝ) / 2) = 2 := by
  constructor <;> norm_num

theorem euler_characteristics : (4 : ℤ) - 6 + 4 = 2 ∧ (1 : ℤ) - 2 + 1 = 0 := by
  constructor <;> norm_num

theorem conformal_null (Ω qv : ℝ) (hΩ : Ω ≠ 0) : Ω ^ 2 * qv = 0 ↔ qv = 0 := by
  constructor
  · intro h
    have h2 : Ω ^ 2 ≠ 0 := pow_ne_zero 2 hΩ
    rcases mul_eq_zero.mp h with h3 | h3
    · exact absurd h3 h2
    · exact h3
  · intro h; rw [h, mul_zero]

end

end WikiPhysics.LorentzianManifold
