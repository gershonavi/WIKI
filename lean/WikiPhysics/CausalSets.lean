import WikiPhysics.Basic

/-!
# Causal sets (קבוצות סיבתיות)

**Experimental axiom**: the observed cosmological constant in Planck units,
`Λ ℓ_P² = 3 Ω_Λ H₀² ℓ_P²/c²`, from Planck 2018 (`Ω_Λ = 0.6847 ± 0.0073`,
`H₀ = 67.36 ± 0.54 km/s/Mpc`), which gives `2.845e-122` with a propagated relative
uncertainty of about 2 %; the bar `[2.78e-122, 2.92e-122]` is *ours* (propagated, not a
published number for this combination). Sorkin's causal-set argument predicts only an
**order of magnitude**, `Λ ~ V^{-1/2}` with `V` the past four-volume in Planck units; we take
`V = (t₀/t_P)⁴` with `t₀ = 13.797 Gyr` (an O(1)-factor estimate, ours). The theorem
`lambda_order_of_magnitude` proves that this estimate lies within a factor 10 of every value
in the bar, and `naive_qft_outside` that the naive estimate `Λ ℓ_P² ~ 1` is outside it.

Exact checks of the article:
* the causal relation of 2D Minkowski space is transitive (a partial-order axiom);
* Myrheim–Meyer ordering fractions `f(d) = Γ(d+1)Γ(d/2)/(2Γ(3d/2))`:
  `f(2) = 1/2`, `f(3) = 8/35`, `f(4) = 1/10`.
-/

namespace WikiPhysics.CausalSets

open Real

theorem causal_transitive (t1 x1 t2 x2 t3 x3 : ℝ) (h12 : |x2 - x1| ≤ t2 - t1)
    (h23 : |x3 - x2| ≤ t3 - t2) : |x3 - x1| ≤ t3 - t1 := by
  have := abs_sub_le x3 x2 x1
  linarith

theorem f2 : Real.Gamma (2 + 1) * Real.Gamma (2 / 2) / (2 * Real.Gamma (3 * 2 / 2)) = 1 / 2 := by
  have h : (3:ℝ) * 2 / 2 = 2 + 1 := by norm_num
  have h1 : (2:ℝ) / 2 = 1 := by norm_num
  rw [h, h1, Real.Gamma_one]
  have : Real.Gamma (2 + 1) ≠ 0 := by
    rw [show (2:ℝ) + 1 = ((2:ℕ):ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; positivity
  field_simp

theorem f4 : Real.Gamma (4 + 1) * Real.Gamma (4 / 2) / (2 * Real.Gamma (3 * 4 / 2)) = 1 / 10 := by
  have e1 : Real.Gamma (4 + 1) = 24 := by
    rw [show (4:ℝ) + 1 = ((4:ℕ):ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num [Nat.factorial]
  have e2 : Real.Gamma (4 / 2) = 1 := by
    rw [show (4:ℝ) / 2 = ((1:ℕ):ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
  have e3 : Real.Gamma (3 * 4 / 2) = 120 := by
    rw [show (3:ℝ) * 4 / 2 = ((5:ℕ):ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num [Nat.factorial]
  rw [e1, e2, e3]; norm_num

theorem f3 : Real.Gamma (3 + 1) * Real.Gamma (3 / 2) / (2 * Real.Gamma (3 * 3 / 2)) = 8 / 35 := by
  have e1 : Real.Gamma (3 + 1) = 6 := by
    rw [show (3:ℝ) + 1 = ((3:ℕ):ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num [Nat.factorial]
  have hpos : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have e3 : Real.Gamma (3 * 3 / 2) = 7 / 2 * (5 / 2 * (3 / 2 * Real.Gamma (3 / 2))) := by
    rw [show (3:ℝ) * 3 / 2 = 7 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (7:ℝ) / 2 = 5 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (5:ℝ) / 2 = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  rw [e1, e3]
  field_simp
  ring

/-- Observed `Λ ℓ_P²`. -/
axiom lambda_obs : ℝ
def lambda_bar : Bar := ⟨2.78e-122, 2.92e-122⟩
axiom lambda_obs_bar : lambda_bar.mem lambda_obs

/-- Causal-set estimate `V^{-1/2} = (t_P/t₀)²`. -/
noncomputable def lambda_est : ℝ := (5.391247e-44 / (13.797e9 * 3.15576e7)) ^ 2

theorem lambda_est_value : (1.53e-122:ℝ) < lambda_est ∧ lambda_est < 1.54e-122 := by
  unfold lambda_est; constructor <;> norm_num

theorem lambda_order_of_magnitude : lambda_obs / 10 < lambda_est ∧ lambda_est < 10 * lambda_obs := by
  have h := lambda_obs_bar
  have he := lambda_est_value
  simp only [lambda_bar, Bar.mem] at h
  constructor <;> linarith [h.1, h.2, he.1, he.2]

theorem naive_qft_outside : ¬ lambda_bar.mem 1 := by
  simp only [lambda_bar, Bar.mem]; norm_num

end WikiPhysics.CausalSets
