import WikiPhysics.Basic

/-!
# Conformal bootstrap (בוטסטרפ קונפורמי)

Exact statements:
* `gaussian_crossing`: `G = 1 + uⁿ + (u/v)ⁿ` satisfies `vⁿ G(u,v) = uⁿ G(v,u)`;
* `derivative_step`: the third derivative of `exp(-e^t x)` at 0, written with `y = x`, minus the first is `3x² - x³`;
* `gap_bound`: the by-hand modular bound. For finitely many levels with positive weights: if `Σ x e^{-x} = 0` and
  `Σ x²(x-3) e^{-x} = 0` including a vacuum with `x₀ < 0`, then some other level has `x ≤ 3 - x₀`.
  (A real theory has infinitely many levels; the convergence of the sums is not treated.)
* `bound_examples`: four known theories lie below `3/(2π) + c/6`.

3D Ising (Chang et al., arXiv:2411.15300): Δσ = 0.518148806(24), Δε = 1.41262528(29); `exponents`.
Experiment (axioms, PMMA in 3-octanone, light scattering, arXiv:1310.6720): ν = 0.61 ± 0.03, γ = 1.25 ± 0.20.
* `ising_within_error_bar`, `mean_field_outside_error_bar`; `monte_carlo`: the simulation bars contain the bootstrap.
-/

namespace WikiPhysics.ConformalBootstrap

noncomputable section

theorem gaussian_crossing (u v : ℝ) (n : ℕ) (hu : u ≠ 0) (hv : v ≠ 0) :
    v ^ n * (1 + u ^ n + (u / v) ^ n) = u ^ n * (1 + v ^ n + (v / u) ^ n) := by
  have h1 : v ^ n ≠ 0 := pow_ne_zero n hv
  have h2 : u ^ n ≠ 0 := pow_ne_zero n hu
  rw [div_pow, div_pow]
  field_simp
  ring

theorem derivative_step (x : ℝ) : (-x + 3 * x ^ 2 - x ^ 3) - (-x) = -(x ^ 2 * (x - 3)) := by ring

theorem gap_bound {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (x0 e0 : ℝ) (h0 : x0 < 0) (he : 0 < e0)
    (hw : ∀ i ∈ s, 0 < w i)
    (h1 : x0 * e0 + ∑ i ∈ s, w i * x i = 0)
    (h2 : x0 ^ 2 * (x0 - 3) * e0 + ∑ i ∈ s, w i * (x i ^ 2 * (x i - 3)) = 0) :
    ∃ i ∈ s, x i ≤ 3 - x0 := by
  by_contra hc
  push_neg at hc
  have hne : s.Nonempty := by
    rcases s.eq_empty_or_nonempty with h | h
    · rw [h, Finset.sum_empty, add_zero] at h1
      exact absurd h1 (mul_neg_of_neg_of_pos h0 he).ne
    · exact h
  have hpos : 0 < ∑ i ∈ s, w i * (x i * (x i - x0) * (x i + x0 - 3)) := by
    apply Finset.sum_pos _ hne
    intro i hi
    have a := hc i hi
    have b1 : 0 < x i := by linarith
    have b2 : 0 < x i - x0 := by linarith
    have b3 : 0 < x i + x0 - 3 := by linarith
    exact mul_pos (hw i hi) (mul_pos (mul_pos b1 b2) b3)
  have hsum : ∑ i ∈ s, w i * (x i * (x i - x0) * (x i + x0 - 3)) =
      ∑ i ∈ s, w i * (x i ^ 2 * (x i - 3)) - (x0 ^ 2 - 3 * x0) * ∑ i ∈ s, w i * x i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have e1 : ∑ i ∈ s, w i * x i = -(x0 * e0) := by linarith
  have e2 : ∑ i ∈ s, w i * (x i ^ 2 * (x i - 3)) = -(x0 ^ 2 * (x0 - 3) * e0) := by linarith
  rw [hsum, e1, e2] at hpos
  have : -(x0 ^ 2 * (x0 - 3) * e0) - (x0 ^ 2 - 3 * x0) * -(x0 * e0) = 0 := by ring
  linarith

/-- `3/(2π)` lies between 0.477 and 0.478; Ising, free boson, E₈, Monster -/
theorem bound_examples : (0.477 : ℝ) < 3 / (2 * Real.pi) ∧
    (1 / 8 : ℝ) < 0.477 + (1 / 2) / 6 ∧ (1 / 2 : ℝ) < 0.477 + 1 / 6 ∧ (1 : ℝ) < 0.477 + 8 / 6 ∧ (2 : ℝ) < 0.477 + 24 / 6 := by
  have p := Real.pi_lt_d4
  have q := Real.pi_pos
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  all_goals norm_num

/-! ## Three-dimensional Ising model -/

def dS : ℝ := 0.518148806
def dE : ℝ := 1.41262528
def nu : ℝ := 1 / (3 - dE)
def beta : ℝ := nu * dS
def gam : ℝ := nu * (3 - 2 * dS)

theorem exponents : (0.62997 : ℝ) < nu ∧ nu < (0.62998 : ℝ) ∧ (0.32641 : ℝ) < beta ∧ beta < (0.32642 : ℝ) ∧
    (1.23707 : ℝ) < gam ∧ gam < (1.23708 : ℝ) := by
  unfold gam beta nu dS dE
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

theorem monte_carlo : (pm 0.62998 0.00005).mem nu ∧ (pm 0.518142 0.00002).mem dS ∧ (pm 1.41265 0.00013).mem dE := by
  unfold nu dS dE
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num [pm]

axiom nu_exp : ℝ
axiom nu_exp_bar : (pm 0.61 0.03).mem nu_exp
axiom gam_exp : ℝ
axiom gam_exp_bar : (pm 1.25 0.20).mem gam_exp

theorem ising_within_error_bar : (pm 0.61 0.03).mem nu ∧ (pm 1.25 0.20).mem gam := by
  obtain ⟨h1, h2, _, _, h5, h6⟩ := exponents
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · show (0.61 - 0.03 : ℝ) ≤ nu
    linarith
  · show nu ≤ (0.61 + 0.03 : ℝ)
    linarith
  · show (1.25 - 0.20 : ℝ) ≤ gam
    linarith
  · show gam ≤ (1.25 + 0.20 : ℝ)
    linarith

theorem mean_field_outside_error_bar : (0.5 : ℝ) < nu_exp ∧ (1 : ℝ) < gam_exp := by
  have h1 : (0.61 - 0.03 : ℝ) ≤ nu_exp := nu_exp_bar.1
  have h2 : (1.25 - 0.20 : ℝ) ≤ gam_exp := gam_exp_bar.1
  norm_num at h1 h2
  constructor <;> linarith

end

end WikiPhysics.ConformalBootstrap
