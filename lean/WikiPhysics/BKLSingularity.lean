import WikiPhysics.Basic

/-!
# BKL singularity (סינגולריות BKL)

The BKL (Belinski–Khalatnikov–Lifshitz) singularity is a purely theoretical
construction: there is **no experimental axiom** in this file.  Nothing
measured near a cosmological singularity is available, so no `*_within_error_bar`
theorem can be stated honestly.  The file instead checks the exact algebra
used in the article:

* the Kasner parametrisation `p(u)` satisfies both Kasner conditions,
  `Σ p = 1` and `Σ p² = 1` (eqs. 3–5);
* the symmetry `u ↦ 1/u` (eq. 6) and the worked example `u = 2`;
* the BKL bounce rule (eq. 35) maps the exponents of `u` to those of `u - 1`
  (eq. 37), and it preserves the Kasner conditions for *any* Kasner triple;
* the first integral `H = 1/x + y` of the map `ST` and the invariance of the
  density `1/(1 + x y)²` under the shift `T` (eqs. 79e–79g, including the
  Jacobian `(x⁻_{s+1}/x⁺_s)²`);
* the stationarity of the Gauss density `w(x) = 1/((1+x) ln 2)`: each term of
  the transfer sum telescopes, and the finite sum of the first `n` terms is
  `1/(1+x) - 1/(n+1+x)`;
* the normalisation of the era-length distribution `W(k)` (eq. 76):
  `∏_{k=1}^{n} (k+1)²/(k(k+2)) = 2(n+1)/(n+2)`, so `Σ W(k) = log₂ 2 = 1`.

Statistical constants such as `π²/(6 ln 2) = 2.37` or `D_τ = 3.5 s` were
checked numerically (simulation of the Gauss map) in the article, not here.
-/

namespace WikiPhysics.BKLSingularity

/-- Kasner exponents in the Lifshitz–Khalatnikov parametrisation. -/
noncomputable def p1 (u : ℝ) : ℝ := -u / (1 + u + u ^ 2)
noncomputable def p2 (u : ℝ) : ℝ := (1 + u) / (1 + u + u ^ 2)
noncomputable def p3 (u : ℝ) : ℝ := u * (1 + u) / (1 + u + u ^ 2)

lemma den_pos (u : ℝ) : 0 < 1 + u + u ^ 2 := by nlinarith [sq_nonneg (u + 1/2)]

/-- First Kasner condition `p1 + p2 + p3 = 1`. -/
theorem kasner_sum (u : ℝ) : p1 u + p2 u + p3 u = 1 := by
  have h := (den_pos u).ne'
  unfold p1 p2 p3
  field_simp
  ring

/-- Second Kasner condition `p1² + p2² + p3² = 1`. -/
theorem kasner_sq (u : ℝ) : p1 u ^ 2 + p2 u ^ 2 + p3 u ^ 2 = 1 := by
  have h := (den_pos u).ne'
  unfold p1 p2 p3
  field_simp
  ring

/-- Worked example `u = 2`: `(p1,p2,p3) = (-2/7, 3/7, 6/7)`. -/
theorem example_u2 : p1 2 = -2/7 ∧ p2 2 = 3/7 ∧ p3 2 = 6/7 := by
  unfold p1 p2 p3; norm_num

/-- Symmetry `u ↦ 1/u` (eq. 6): `p1` is unchanged, `p2` and `p3` swap. -/
theorem inv_symmetry (u : ℝ) (hu : 0 < u) :
    p1 (1/u) = p1 u ∧ p2 (1/u) = p3 u ∧ p3 (1/u) = p2 u := by
  have h := (den_pos u).ne'
  have hu' := hu.ne'
  have h2 : (1 + 1/u + (1/u) ^ 2) ≠ 0 := (den_pos (1/u)).ne'
  unfold p1 p2 p3
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- The BKL bounce rule (eq. 35) applied to `p(u)` gives `p(u-1)` (eq. 37):
`p'_l = p2(u-1)`, `p'_m = p1(u-1)`, `p'_n = p3(u-1)`. -/
theorem bounce_shifts_u (u : ℝ) (hu : 1 < u) :
    let a := -p1 u
    a / (1 - 2*a) = p2 (u-1) ∧
    -(2*a - p2 u) / (1 - 2*a) = p1 (u-1) ∧
    (p3 u - 2*a) / (1 - 2*a) = p3 (u-1) := by
  intro a
  have hD := (den_pos u).ne'
  have hD' := (den_pos (u-1)).ne'
  have h1 : (1 + u + u ^ 2) - 2*u ≠ 0 := by nlinarith [sq_nonneg (u - 1/2)]
  have ha : 1 - 2*a = (1 + (u-1) + (u-1)^2) / (1 + u + u^2) := by
    simp only [a, p1]; field_simp; ring
  rw [ha]
  simp only [a, p1, p2, p3]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- The bounce rule preserves both Kasner conditions for any Kasner triple
with `p1 < 0` (so `|p1| = -p1`) and `1 - 2|p1| = 1 + 2 p1 ≠ 0`. -/
theorem bounce_preserves_kasner (q1 q2 q3 : ℝ)
    (hs : q1 + q2 + q3 = 1) (hq : q1^2 + q2^2 + q3^2 = 1)
    (hd : 1 + 2*q1 ≠ 0) :
    (-q1) / (1 + 2*q1) + (-(-2*q1 - q2)) / (1 + 2*q1) + (q3 + 2*q1) / (1 + 2*q1) = 1 ∧
    ((-q1) / (1 + 2*q1))^2 + ((-(-2*q1 - q2)) / (1 + 2*q1))^2
      + ((q3 + 2*q1) / (1 + 2*q1))^2 = 1 := by
  have hq3 : q3 = 1 - q1 - q2 := by linarith
  subst hq3
  constructor
  · rw [div_add_div_same, div_add_div_same, div_eq_one_iff_eq hd]
    ring
  · rw [div_pow, div_pow, div_pow, div_add_div_same, div_add_div_same,
      div_eq_one_iff_eq (pow_ne_zero 2 hd)]
    linear_combination hq

/-- First integral of `ST` (eq. after 79e): with `n = ⌊1/x⌋`,
`x'' = 1/(n + y)`, `y'' = {1/x}`, one has `1/x'' + y'' = 1/x + y`. -/
theorem ST_first_integral (x y : ℝ) (h : (⌊1/x⌋ : ℝ) + y ≠ 0) :
    1 / (1 / ((⌊1/x⌋ : ℝ) + y)) + Int.fract (1/x) = 1/x + y := by
  rw [one_div_one_div]
  have := Int.floor_add_fract (1/x)
  linarith

/-- Invariance of the density `P(x,y) = 1/(1+xy)²` (eq. 79g) under the shift
`T : (x,y) ↦ (1/x - n, 1/(n+y))` on the strip where `⌊1/x⌋ = n`, with the
Jacobian `J = (y'/x)²` (eq. 79f). -/
theorem density_invariant (x y n : ℝ) (hx : 0 < x) (hy : 0 ≤ y) (hn : 0 < n + y) :
    1 / (1 + (1/x - n) * (1/(n+y))) ^ 2 * ((1/(n+y)) / x) ^ 2
      = 1 / (1 + x*y) ^ 2 := by
  have hxy : 0 < 1 + x*y := by positivity
  have h1 : 1 + (1/x - n) * (1/(n+y)) = (1 + x*y) / (x*(n+y)) := by
    field_simp; ring
  rw [h1]
  field_simp

/-- One term of the Gauss transfer sum telescopes:
`w(1/(k+x))/(k+x)² = 1/(k+x) - 1/(k+x+1)` (with `w(y) = 1/(1+y)`). -/
theorem gauss_term (k x : ℝ) (h : 0 < k + x) :
    1 / (1 + 1/(k+x)) / (k+x)^2 = 1/(k+x) - 1/(k+x+1) := by
  have h' : 0 < k + x + 1 := by linarith
  field_simp
  ring

/-- Finite stationarity sum: `Σ_{k=1}^{n} [1/(k+x) - 1/(k+x+1)] = 1/(1+x) - 1/(n+1+x)`,
which tends to `1/(1+x) = w(x) ln 2` as `n → ∞`. -/
theorem gauss_telescope (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    (Finset.range n).sum (fun k => 1/((k:ℝ)+1+x) - 1/((k:ℝ)+1+x+1))
      = 1/(1+x) - 1/((n:ℝ)+1+x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Normalisation of the era-length distribution (eq. 76):
`∏_{k=1}^{n} (k+1)²/(k(k+2)) = 2(n+1)/(n+2)`; its `log₂` tends to `log₂ 2 = 1`. -/
theorem W_product (n : ℕ) :
    (Finset.range n).prod (fun k => ((k:ℝ)+2)^2 / (((k:ℝ)+1)*((k:ℝ)+3)))
      = 2*((n:ℝ)+1)/((n:ℝ)+2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    have h1 : (n:ℝ) + 2 ≠ 0 := by positivity
    have h2 : (n:ℝ) + 1 + 2 ≠ 0 := by positivity
    have h3 : ((n:ℝ) + 1) * ((n:ℝ) + 3) ≠ 0 := by positivity
    field_simp
    ring

end WikiPhysics.BKLSingularity
