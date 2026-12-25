import WikiPhysics.Basic

/-!
# Klimontovich S-theorem (משפט S של קלימונטוביץ')

No experimental axiom. Discrete (finite-state) version of the theorem, plus the Gaussian example.

* `gibbs_inequality`: for positive distributions `p, q` on `Fin n` with equal total mass,
  `Σ pᵢ log(pᵢ/qᵢ) ≥ 0` (from `log x ≤ x − 1`);
* `s_theorem_identity`: if the renormalised reference is a Gibbs distribution
  `log qᵢ = (F − Hᵢ)/T` of the reference effective Hamiltonian, and the mean effective energy is
  the same in both states (`Σ pᵢ Hᵢ = Σ qᵢ Hᵢ`, `Σ p = Σ q = 1`), then
  `S̃₀ − S = Σ pᵢ log(pᵢ/qᵢ)`;
* `s_theorem`: hence `S̃₀ ≥ S` — the state `p` is the more ordered one;
* Gaussian example: for `N(m, s)` against the renormalised reference `N(0, s + m²)`,
  `½ log((s+m²)/s) + (s + m²)/(2(s+m²)) − ½ = ½ log(1 + m²/s) ≥ 0`;
* Van der Pol generator at threshold: `⟨E⟩ = √(2D/(πb))`, between 0.797 and 0.798 for `D = b = 1`.
-/

namespace WikiPhysics.KlimontovichSTheorem

open Real Finset

theorem gibbs_inequality {n : ℕ} (p q : Fin n → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hsum : ∑ i, p i = ∑ i, q i) : 0 ≤ ∑ i, p i * Real.log (p i / q i) := by
  have key : ∀ i ∈ (univ : Finset (Fin n)), p i - q i ≤ p i * Real.log (p i / q i) := by
    intro i _
    have h1 := Real.log_le_sub_one_of_pos (div_pos (hq i) (hp i))
    have h2 : Real.log (p i / q i) = -Real.log (q i / p i) := by
      rw [← Real.log_inv, inv_div]
    rw [h2]
    have hpi : p i ≠ 0 := (hp i).ne'
    have h3 : p i * (q i / p i) = q i := by field_simp <;> ring
    nlinarith [hp i]
  have := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, hsum, sub_self] at this
  exact this

theorem s_theorem_identity {n : ℕ} (p q H : Fin n → ℝ) (F T : ℝ) (hT : T ≠ 0)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hgibbs : ∀ i, Real.log (q i) = (F - H i) / T)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1)
    (henergy : ∑ i, p i * H i = ∑ i, q i * H i) :
    (-∑ i, q i * Real.log (q i)) - (-∑ i, p i * Real.log (p i)) =
      ∑ i, p i * Real.log (p i / q i) := by
  have hqlog : ∑ i, q i * Real.log (q i) = ∑ i, p i * Real.log (q i) := by
    simp only [hgibbs]
    have e1 : ∀ r : Fin n → ℝ, ∑ i, r i * ((F - H i) / T) =
        (F * ∑ i, r i - ∑ i, r i * H i) / T := by
      intro r
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [e1 q, e1 p, hp1, hq1, henergy]
  have hdiv : ∀ i, p i * Real.log (p i / q i) = p i * Real.log (p i) - p i * Real.log (q i) := by
    intro i; rw [Real.log_div (hp i).ne' (hq i).ne']; ring
  simp only [hdiv, Finset.sum_sub_distrib]
  rw [hqlog]; ring

theorem s_theorem {n : ℕ} (p q H : Fin n → ℝ) (F T : ℝ) (hT : T ≠ 0)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hgibbs : ∀ i, Real.log (q i) = (F - H i) / T)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1)
    (henergy : ∑ i, p i * H i = ∑ i, q i * H i) :
    -∑ i, p i * Real.log (p i) ≤ -∑ i, q i * Real.log (q i) := by
  have h := s_theorem_identity p q H F T hT hp hq hgibbs hp1 hq1 henergy
  have g := gibbs_inequality p q hp hq (by rw [hp1, hq1])
  linarith

theorem gaussian_example (m s : ℝ) (hs : 0 < s) :
    1 / 2 * Real.log ((s + m ^ 2) / s) + (s + m ^ 2) / (2 * (s + m ^ 2)) - 1 / 2 =
      1 / 2 * Real.log (1 + m ^ 2 / s) := by
  have h1 : s + m ^ 2 ≠ 0 := by positivity
  have hs' : s ≠ 0 := hs.ne'
  have h2 : (s + m ^ 2) / (2 * (s + m ^ 2)) = 1 / 2 := by field_simp <;> ring
  have h3 : (s + m ^ 2) / s = 1 + m ^ 2 / s := by field_simp <;> ring
  rw [h2, h3]; ring

theorem gaussian_nonneg (m s : ℝ) (hs : 0 < s) : 0 ≤ 1 / 2 * Real.log (1 + m ^ 2 / s) := by
  have : 1 ≤ 1 + m ^ 2 / s := by have := div_nonneg (sq_nonneg m) hs.le; linarith
  have := Real.log_nonneg this
  linarith

theorem vdp_threshold_mean : 0.797 < Real.sqrt (2 / π) ∧ Real.sqrt (2 / π) < 0.798 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp := Real.pi_pos
  constructor
  · rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ hp]; nlinarith
  · rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ hp]; nlinarith

end WikiPhysics.KlimontovichSTheorem
