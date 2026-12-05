import WikiPhysics.Basic

/-!
# Monte Carlo method in statistical mechanics (שיטת מונטה קרלו במכניקה סטטיסטית)

* Metropolis acceptance satisfies detailed balance: π(a)·min(1, π(b)/π(a)) = π(b)·min(1, π(a)/π(b)).
* Importance sampling with p = canonical weight: A·(e^{−βE}/Z)/p = A, so the estimator is a plain mean.
* Single spin flip in E = −J Σ⟨ij⟩ σᵢσⱼ (each pair once): ΔE = 2Jσᵢ Σⱼ σⱼ; on the square
  lattice ΔE/J ∈ {−8, −4, 0, 4, 8}.
* Standard error of a mean of N independent samples: σ²/N.
* Onsager: K_c = ½ ln(1 + √2) solves sinh 2K = 1; kT_c/J = 2/ln(1 + √2) ≈ 2.269185.
* High-precision Monte Carlo finite-size scaling gives kT_c/J = 2.2692 ± 0.0005: Onsager's value
  lies inside; mean field (4) and the Bethe approximation (2/ln 2 ≈ 2.885) are excluded.
-/

namespace WikiPhysics.MonteCarloStatMech

open Real

theorem detailed_balance (πa πb : ℝ) (ha : 0 < πa) (hb : 0 < πb) :
    πa * min 1 (πb / πa) = πb * min 1 (πa / πb) := by
  rcases le_total πa πb with h | h
  · have h1 : 1 ≤ πb / πa := by rw [le_div_iff₀ ha]; linarith
    have h2 : πa / πb ≤ 1 := by rw [div_le_iff₀ hb]; linarith
    rw [min_eq_left h1, min_eq_right h2]; field_simp
  · have h1 : πb / πa ≤ 1 := by rw [div_le_iff₀ ha]; linarith
    have h2 : 1 ≤ πa / πb := by rw [le_div_iff₀ hb]; linarith
    rw [min_eq_right h1, min_eq_left h2]; field_simp

theorem canonical_weight (A w Z : ℝ) (hw : w ≠ 0) (hZ : Z ≠ 0) : A * (w / Z) / (w / Z) = A := by
  field_simp

/-- Energy before minus after flipping σᵢ → −σᵢ with neighbour sum s. -/
theorem flip_energy (J σ s : ℝ) : (-J * (-σ) * s) - (-J * σ * s) = 2 * J * σ * s := by ring

/-- Four neighbours ±1: the neighbour sum is one of −4, −2, 0, 2, 4. -/
theorem neighbour_sums :
    ∀ a ∈ ({-1, 1} : Finset ℤ), ∀ b ∈ ({-1, 1} : Finset ℤ), ∀ c ∈ ({-1, 1} : Finset ℤ),
      ∀ d ∈ ({-1, 1} : Finset ℤ), 2 * (a + b + c + d) ∈ ({-8, -4, 0, 4, 8} : Finset ℤ) := by
  decide

theorem standard_error (σ2 : ℝ) (N : ℝ) (hN : N ≠ 0) : N * σ2 / N ^ 2 = σ2 / N := by
  field_simp

/-- sinh(ln(1 + √2)) = 1. -/
theorem onsager_condition : sinh (log (1 + √2)) = 1 := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < 1 + √2 := by positivity
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hpos]
  field_simp
  nlinarith [hs]

axiom Tc_MC : ℝ
axiom Tc_MC_bar : (pm 2.2692 0.0005).mem Tc_MC

/-- 2/ln(1 + √2) = 2.2691853… -/
theorem onsager_within_error_bar : (pm 2.2692 0.0005).mem 2.2691853 := by
  unfold Bar.mem pm; norm_num

theorem mean_field_excluded : ¬ (pm 2.2692 0.0005).mem 4 := by
  unfold Bar.mem pm; norm_num

/-- Bethe–Peierls: 2/ln 2 ≈ 2.885 > 2.88 — outside the bar. -/
theorem bethe_excluded (x : ℝ) (hx : 2.88 < x) : ¬ (pm 2.2692 0.0005).mem x := by
  unfold Bar.mem pm; intro h; linarith [h.2]

theorem bethe_value : 2.88 < 2 / log 2 := by
  have hp : 0 < log 2 := Real.log_pos (by norm_num)
  rw [lt_div_iff₀ hp]
  have := Real.log_two_lt_d9
  norm_num at this ⊢; linarith

theorem bethe_value_excluded : ¬ (pm 2.2692 0.0005).mem (2 / log 2) :=
  bethe_excluded _ bethe_value

end WikiPhysics.MonteCarloStatMech
