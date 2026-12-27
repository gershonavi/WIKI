import Mathlib

/-!
# Embedding — שיכון (מתמטיקה)

* `field_hom_injective`: a ring homomorphism between fields is injective.
* `image_is_root`: a ring homomorphism sends a cube root of 2 to a cube root of 2.
* `no_real_embedding`: there is no ring homomorphism ℂ → ℝ, because i² = −1.
* `sqrt2_norm_trace`: (1 + √2)(1 − √2) = −1 and the sum is 2.
* `compact_embedding`: a continuous injection of a compact space into a Hausdorff space is a topological embedding (Mathlib).
* `flat_torus`: the coordinate derivatives of (cos u, sin u, cos v, sin v) have length 1, and the point lies at squared
  distance 2 from the origin.
* `ring_road`: in the plane, |A−B| = |B−C| = |C−D| = |D−A| = 1 and |A−C| = 2 force |B−D| = 0 ≠ 2
  (via the quadrilateral inequality |A−C|² + |B−D|² ≤ 4, proved one coordinate at a time, so it holds in any dimension).
* `irrational_line`: 5√2 and 12√2 are within 0.072 and 0.030 of integers.

No experimental axiom: this is pure mathematics. The theorems of Whitney and Nash are quoted, not proved.
* `cayley`: g ↦ (x ↦ gx) is injective, so every group embeds in a permutation group.
* `biquadratic`: √2 + √3 is a root of x⁴ − 10x² + 1 (for any a² = 2, b² = 3, so for all four embeddings).
* `K5_not_planar`: Euler's formula with 3F ≤ 2E is impossible for V = 5, E = 10; `circle_not_in_line`: the zero of f(θ) − f(θ+π).
* `frechet_ring_road`: the four towns embed without distortion in the maximum metric.
-/

namespace WikiPhysics.EmbeddingExamples

theorem field_hom_injective {K L : Type*} [Field K] [Field L] (f : K →+* L) : Function.Injective f := f.injective

theorem image_is_root {K : Type*} [Field K] (f : K →+* ℂ) (a : K) (h : a ^ 3 = 2) : (f a) ^ 3 = 2 := by
  rw [← map_pow, h, map_ofNat]

theorem no_real_embedding (f : ℂ →+* ℝ) : False := by
  have h : (f Complex.I) ^ 2 = -1 := by rw [← map_pow, Complex.I_sq, map_neg, map_one]
  nlinarith [sq_nonneg (f Complex.I)]

theorem sqrt2_norm_trace :
    (1 + Real.sqrt 2) * (1 - Real.sqrt 2) = -1 ∧ (1 + Real.sqrt 2) + (1 - Real.sqrt 2) = 2 := by
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · linear_combination -h
  · ring

theorem compact_embedding {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space Y]
    (f : X → Y) (hc : Continuous f) (hi : Function.Injective f) : Topology.IsClosedEmbedding f :=
  hc.isClosedEmbedding hi

theorem flat_torus (u v : ℝ) :
    (-Real.sin u) ^ 2 + Real.cos u ^ 2 = 1 ∧
      Real.cos u ^ 2 + Real.sin u ^ 2 + Real.cos v ^ 2 + Real.sin v ^ 2 = 2 := by
  have h1 := Real.sin_sq_add_cos_sq u
  have h2 := Real.sin_sq_add_cos_sq v
  constructor
  · linear_combination h1
  · linear_combination h1 + h2

/-- one coordinate: (a−c)² + (b−d)² ≤ (a−b)² + (b−c)² + (c−d)² + (d−a)² -/
theorem quadrilateral (a b c d : ℝ) :
    (a - c) ^ 2 + (b - d) ^ 2 ≤ (a - b) ^ 2 + (b - c) ^ 2 + (c - d) ^ 2 + (d - a) ^ 2 := by
  nlinarith [sq_nonneg (a - b + c - d)]

/-- in the plane: four sides of length 1 and a diagonal of length 2 force the other diagonal to vanish -/
theorem ring_road (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ)
    (h1 : (a₁ - b₁) ^ 2 + (a₂ - b₂) ^ 2 = 1) (h2 : (b₁ - c₁) ^ 2 + (b₂ - c₂) ^ 2 = 1)
    (h3 : (c₁ - d₁) ^ 2 + (c₂ - d₂) ^ 2 = 1) (h4 : (d₁ - a₁) ^ 2 + (d₂ - a₂) ^ 2 = 1)
    (h5 : (a₁ - c₁) ^ 2 + (a₂ - c₂) ^ 2 = 4) : (b₁ - d₁) ^ 2 + (b₂ - d₂) ^ 2 ≤ 0 := by
  have q1 := quadrilateral a₁ b₁ c₁ d₁
  have q2 := quadrilateral a₂ b₂ c₂ d₂
  linarith

theorem irrational_line :
    |5 * Real.sqrt 2 - 7| < 0.072 ∧ |12 * Real.sqrt 2 - 17| < 0.030 := by
  have s1 : (1.4142 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt 2 < 1.4143 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> rw [abs_lt] <;> constructor <;> linarith

theorem cayley {G : Type*} [Group G] : Function.Injective (fun g : G => Equiv.mulLeft g) := by
  intro g h e
  have := congrArg (fun p : Equiv.Perm G => p 1) e
  simpa using this

theorem biquadratic (a b : ℝ) (ha : a ^ 2 = 2) (hb : b ^ 2 = 3) : (a + b) ^ 4 - 10 * (a + b) ^ 2 + 1 = 0 := by
  have hs : (a + b) ^ 2 = 5 + 2 * a * b := by linear_combination ha + hb
  have hp : (a * b) ^ 2 = 6 := by rw [mul_pow, ha, hb]; norm_num
  linear_combination ((a + b) ^ 2 + 5 + 2 * a * b - 10) * hs + 4 * hp

theorem K5_not_planar (F : ℤ) (h1 : 5 - 10 + F = 2) (h2 : 3 * F ≤ 2 * 10) : False := by omega

theorem circle_not_in_line (f : ℝ → ℝ) (hf : Continuous f) (hper : ∀ t, f (t + 2 * Real.pi) = f t) :
    ∃ t, f t = f (t + Real.pi) := by
  have hg : Continuous (fun t => f t - f (t + Real.pi)) := by fun_prop
  have hanti : f Real.pi - f (Real.pi + Real.pi) = -(f 0 - f (0 + Real.pi)) := by
    have h := hper 0
    rw [zero_add] at h
    rw [zero_add, ← two_mul, h]; ring
  have hz : (0 : ℝ) ∈ Set.uIcc (f 0 - f (0 + Real.pi)) (f Real.pi - f (Real.pi + Real.pi)) := by
    rw [hanti, Set.mem_uIcc]
    rcases le_total 0 (f 0 - f (0 + Real.pi)) with h | h
    · right; constructor <;> linarith
    · left; constructor <;> linarith
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (a := 0) (b := Real.pi) hg.continuousOn hz
  exact ⟨t, sub_eq_zero.mp ht⟩

def supDist (x y : List ℤ) : ℤ := ((List.zipWith (fun a b => |a - b|) x y).foldl max 0)

theorem frechet_ring_road :
    supDist [0, 1, 2, 1] [1, 0, 1, 2] = 1 ∧ supDist [1, 0, 1, 2] [2, 1, 0, 1] = 1 ∧
      supDist [2, 1, 0, 1] [1, 2, 1, 0] = 1 ∧ supDist [1, 2, 1, 0] [0, 1, 2, 1] = 1 ∧
      supDist [0, 1, 2, 1] [2, 1, 0, 1] = 2 ∧ supDist [1, 0, 1, 2] [1, 2, 1, 0] = 2 := by decide


end WikiPhysics.EmbeddingExamples
