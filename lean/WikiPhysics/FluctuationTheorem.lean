import WikiPhysics.Basic

/-!
# Fluctuation theorem

Checks for the Hebrew article "משפט התנודות":

* nonequilibrium partition identity: if a distribution on a finite set symmetric under `a ↦ -a`
  satisfies `P(-a) = P(a) e^{-a}`, then `⟨e^{-Σ}⟩ = 1`;
* second-law inequality from it, by convexity (`e^x ≥ 1 + x`): `⟨Σ⟩ ≥ 0`; the same argument
  turns the Jarzynski equality `⟨e^{-β W}⟩ = e^{-β ΔF}` into `⟨W⟩ ≥ ΔF`;
* each pair `(a, -a)` contributes `a P(a)(1 - e^{-a}) ≥ 0` to `⟨Σ⟩`;
* a Gaussian whose variance is twice its mean satisfies the fluctuation theorem exactly;
* the dragged-trap model: mean dissipation `v²(t - 1 + e^{-t})` is nonnegative;
* the stiffened trap of the Crooks figure: `ΔF = ½ kT ln 4 = kT ln 2`.
-/

namespace WikiPhysics.FluctuationTheorem

open WikiPhysics

/-- Nonequilibrium partition identity. -/
theorem npi (s : Finset ℝ) (P : ℝ → ℝ) (hs : ∀ a ∈ s, -a ∈ s)
    (hFT : ∀ a ∈ s, P (-a) = P a * Real.exp (-a)) (hnorm : ∑ a ∈ s, P a = 1) :
    ∑ a ∈ s, P a * Real.exp (-a) = 1 := by
  have himg : s.image (fun a => -a) = s := by
    ext b
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact hs a ha
    · intro hb
      exact ⟨-b, hs b hb, neg_neg b⟩
  calc ∑ a ∈ s, P a * Real.exp (-a) = ∑ a ∈ s, P (-a) :=
        Finset.sum_congr rfl (fun a ha => (hFT a ha).symm)
    _ = ∑ b ∈ s.image (fun a => -a), P b := by
        rw [Finset.sum_image]
        intro x _ y _ hxy
        exact neg_injective hxy
    _ = 1 := by rw [himg, hnorm]

/-- Jensen-type inequality: from `⟨e^{-β(W - ΔF)}⟩ = 1` it follows that `⟨W⟩ ≥ ΔF`. -/
theorem mean_ge_of_exp_avg {ι : Type*} (s : Finset ι) (p W : ι → ℝ) (β ΔF : ℝ) (hβ : 0 < β)
    (hp : ∀ i ∈ s, 0 ≤ p i) (h1 : ∑ i ∈ s, p i = 1)
    (hJ : ∑ i ∈ s, p i * Real.exp (-β * (W i - ΔF)) = 1) :
    ΔF ≤ ∑ i ∈ s, p i * W i := by
  have key : ∑ i ∈ s, p i * (1 - β * (W i - ΔF)) ≤ ∑ i ∈ s, p i * Real.exp (-β * (W i - ΔF)) := by
    apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (hp i hi)
    have := Real.add_one_le_exp (-β * (W i - ΔF))
    linarith
  have expand : ∑ i ∈ s, p i * (1 - β * (W i - ΔF)) =
      ∑ i ∈ s, p i - β * ∑ i ∈ s, p i * W i + β * ΔF * ∑ i ∈ s, p i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [expand, h1, hJ] at key
  by_contra hc
  push_neg at hc
  have : 0 < β * (ΔF - ∑ i ∈ s, p i * W i) := mul_pos hβ (by linarith)
  nlinarith

/-- Second-law inequality: the NPI `⟨e^{-Σ}⟩ = 1` implies `⟨Σ⟩ ≥ 0`. -/
theorem second_law_inequality {ι : Type*} (s : Finset ι) (p S : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (h1 : ∑ i ∈ s, p i = 1)
    (hN : ∑ i ∈ s, p i * Real.exp (-S i) = 1) : 0 ≤ ∑ i ∈ s, p i * S i := by
  apply mean_ge_of_exp_avg s p S 1 0 one_pos hp h1
  simpa using hN

/-- Each pair `(a, -a)` contributes `a P(a) - a P(-a) = a P(a)(1 - e^{-a}) ≥ 0`. -/
theorem pair_nonneg (a Pa : ℝ) (hP : 0 ≤ Pa) : 0 ≤ a * (Pa - Pa * Real.exp (-a)) := by
  rcases le_total 0 a with ha | ha
  · have h : Real.exp (-a) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    have : 0 ≤ Pa - Pa * Real.exp (-a) := by nlinarith [mul_le_mul_of_nonneg_left h hP]
    exact mul_nonneg ha this
  · have h : 1 ≤ Real.exp (-a) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    have : Pa - Pa * Real.exp (-a) ≤ 0 := by nlinarith [mul_le_mul_of_nonneg_left h hP]
    exact mul_nonneg_of_nonpos_of_nonpos ha this

/-- A Gaussian of mean `μ` and variance `σ² = 2μ`: the log-ratio of densities at `A` and `-A`
is `[(A+μ)² - (A-μ)²]/(2σ²) = A`. -/
theorem gaussian_ft (A μ : ℝ) (hμ : μ ≠ 0) :
    ((A + μ) ^ 2 - (A - μ) ^ 2) / (2 * (2 * μ)) = A := by
  field_simp <;> ring

/-- Dragged trap (units `γ = κ = kT = 1`): `⟨Σ_t⟩ = v²(t - 1 + e^{-t}) ≥ 0`. -/
theorem drag_mean_nonneg (v t : ℝ) : 0 ≤ v ^ 2 * (t - 1 + Real.exp (-t)) := by
  have := Real.add_one_le_exp (-t)
  have h : 0 ≤ t - 1 + Real.exp (-t) := by linarith
  positivity

/-- Its derivative in `t` is `v²(1 - e^{-t})`: dissipation grows at the steady rate `v²` once the
bead has caught up with the trap. -/
theorem drag_mean_deriv (v t : ℝ) :
    HasDerivAt (fun s => v ^ 2 * (s - 1 + Real.exp (-s))) (v ^ 2 * (1 - Real.exp (-t))) t := by
  have h1 : HasDerivAt (fun s => -s) (-1) t := (hasDerivAt_id t).neg
  have h2 := (Real.hasDerivAt_exp (-t)).comp t h1
  have h3 := (((hasDerivAt_id t).sub_const 1).add h2).const_mul (v ^ 2)
  exact h3.congr_deriv (by ring)

/-- Harmonic trap stiffened from `κ` to `4κ`: `ΔF = ½ kT ln(4κ/κ) = kT ln 2`. -/
theorem crooks_dF : (1 : ℝ) / 2 * Real.log 4 = Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast
  ring

theorem log_two_value : 0.6931 < Real.log 2 ∧ Real.log 2 < 0.6932 := by
  constructor
  · linarith [Real.log_two_gt_d9]
  · linarith [Real.log_two_lt_d9]

end WikiPhysics.FluctuationTheorem
