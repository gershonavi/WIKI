import WikiPhysics.Basic

/-!
# Riemann zeta function — פונקציית זטא של רימן

Statements about Mathlib's `riemannZeta` (the analytically continued function), restated for the article:
* `series`, `euler_product`: the Dirichlet series and the Euler product for Re s > 1.
* `basel`, `zeta_four`, `zeta_at_zero`, `zeta_at_neg_one`, `trivial_zeros`: special values.
* `functional_equation`: ξ(1−s) = ξ(s); `residue`: (s−1)ζ(s) → 1; `no_zeros_right`: no zeros for Re s ≥ 1.

Elementary steps proved here: the 3-4-1 identity, the elementary integral 1/(s−1) − 1/s, the arithmetic of the worked examples
(partial Euler product 1225/768, Euler–Maclaurin values of ζ(0), ζ(−1) and the N = 5 approximation of ζ(3), lcm(1..10) = 2520).

**Experimental axiom** (published standard uncertainty): the Stefan–Boltzmann constant of Quinn & Martin,
Phil. Trans. R. Soc. A 316 (1985) 85, σ = 5.66967(76)e−8 W m⁻² K⁻⁴. Planck's law gives σ = 12π k⁴ ζ(4)/(h³c²).
`zeta_four_within_error_bar`: with the mathematical value of ζ(4) the prediction lies inside the bar.

**Not proved here:** the continuation, the theta-function proof, the zeros and their number, the explicit formula, universality.
The Riemann hypothesis is not used.
-/

namespace WikiPhysics.RiemannZetaMain

noncomputable section

open Complex Filter Topology

theorem series (s : ℂ) (hs : 1 < s.re) : riemannZeta s = ∑' n : ℕ, 1 / (n : ℂ) ^ s :=
  zeta_eq_tsum_one_div_nat_cpow hs

theorem euler_product (s : ℂ) (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => (1 - (p : ℂ) ^ (-s))⁻¹) (riemannZeta s) :=
  riemannZeta_eulerProduct_hasProd hs

theorem basel : riemannZeta 2 = (Real.pi : ℂ) ^ 2 / 6 := riemannZeta_two

theorem zeta_four : riemannZeta 4 = (Real.pi : ℂ) ^ 4 / 90 := riemannZeta_four

theorem zeta_at_zero : riemannZeta 0 = -1 / 2 := riemannZeta_zero

theorem zeta_at_neg_one : riemannZeta (-1) = -1 / 12 := by
  have h := riemannZeta_neg_nat_eq_bernoulli 1
  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_two] at h
  push_cast at h
  rw [h]; norm_num

theorem trivial_zeros (n : ℕ) : riemannZeta (-2 * (n + 1)) = 0 := riemannZeta_neg_two_mul_nat_add_one n

theorem functional_equation (s : ℂ) : completedRiemannZeta (1 - s) = completedRiemannZeta s :=
  completedRiemannZeta_one_sub s

theorem residue : Tendsto (fun s => (s - 1) * riemannZeta s) (𝓝[≠] 1) (𝓝 1) := riemannZeta_residue_one

theorem no_zeros_right (s : ℂ) (hs : 1 ≤ s.re) : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs

theorem three_four_one (x : ℝ) : 3 + 4 * Real.cos x + Real.cos (2 * x) = 2 * (1 + Real.cos x) ^ 2 := by
  rw [Real.cos_two_mul]; ring

theorem three_four_one_nonneg (x : ℝ) : 0 ≤ 3 + 4 * Real.cos x + Real.cos (2 * x) := by
  rw [three_four_one]; positivity

theorem polar_part (s : ℝ) (h0 : s ≠ 0) (h1 : s - 1 ≠ 0) : 1 / (s - 1) - 1 / s = 1 / (s * (s - 1)) := by
  first | (field_simp; done) | (field_simp; ring1)

theorem euler_product_four_primes : (4 / 3 : ℚ) * (9 / 8) * (25 / 24) * (49 / 48) = 1225 / 768 := by norm_num

theorem ten_terms : (1.54976 : ℝ) < ∑ n ∈ Finset.range 10, 1 / ((n : ℝ) + 1) ^ 2 ∧
    ∑ n ∈ Finset.range 10, 1 / ((n : ℝ) + 1) ^ 2 < (1.54977 : ℝ) := by
  constructor <;> norm_num [Finset.sum_range_succ]

theorem euler_maclaurin_values :
    (1 / ((0 : ℚ) - 1) + 1 / 2 + 0 / 12 = -1 / 2) ∧ (1 / ((-1 : ℚ) - 1) + 1 / 2 + (-1) / 12 = -1 / 12) := by
  norm_num

theorem zeta_three_five_terms :
    |(1 + 1 / 8 + 1 / 27 + 1 / 64 + 1 / 50 + 1 / 250 + 3 / 12 / 625 - 60 / 720 / 15625 : ℝ) - 1.2020567| < 1e-7 := by
  rw [abs_lt]; constructor <;> norm_num

theorem psi_example : 2 ^ 3 * 3 ^ 2 * 5 * 7 = 2520 ∧ Nat.lcm (Nat.lcm 8 9) (Nat.lcm 5 7) = 2520 := by
  constructor <;> norm_num

/-! ### Black-body radiation -/

/-- σ = 12 π k⁴ ζ(4) / (h³ c²) with ζ(4) = π⁴/90 -/
def sigma_from_zeta : ℝ := 12 * Real.pi * kB ^ 4 * (Real.pi ^ 4 / 90) / (h ^ 3 * c ^ 2)

theorem sigma_usual_form : sigma_from_zeta = 2 * Real.pi ^ 5 * kB ^ 4 / (15 * h ^ 3 * c ^ 2) := by
  have hh : h ≠ 0 := by unfold h; norm_num
  have hc : c ≠ 0 := by unfold c; norm_num
  unfold sigma_from_zeta
  first | (field_simp; done) | (field_simp; ring1) | (field_simp; norm_num)

axiom sigma_meas : ℝ
/-- W m⁻² K⁻⁴, published standard uncertainty -/
axiom sigma_meas_bar : (pm 5.66967e-8 0.00076e-8).mem sigma_meas

theorem zeta_four_within_error_bar : (pm 5.66967e-8 0.00076e-8).mem sigma_from_zeta := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have a : (3.141592 : ℝ) ^ 5 < Real.pi ^ 5 := pow_lt_pow_left₀ p1 (by norm_num) (by norm_num)
  have b : Real.pi ^ 5 < (3.141593 : ℝ) ^ 5 := pow_lt_pow_left₀ p2 (by linarith) (by norm_num)
  rw [sigma_usual_form]
  unfold kB h c
  constructor
  · change (5.66967e-8 : ℝ) - 0.00076e-8 ≤ _
    rw [le_div_iff₀ (by norm_num)]; nlinarith [a]
  · change _ ≤ (5.66967e-8 : ℝ) + 0.00076e-8
    rw [div_le_iff₀ (by norm_num)]; nlinarith [b]

end

end WikiPhysics.RiemannZetaMain
