import WikiPhysics.Basic

/-!
# Condensed matter physics — פיזיקה של חומר מעובה

* `landau_min`, `landau_energy`, `landau_example`: the minimum of a(T−T_c)m² + bm⁴ below T_c, its depth
  −a²(T_c−T)²/4b, and m² = 1/4 and 1/100 at T = 0.75 and 0.99.
* `chain_dispersion`: K(2 − 2cos θ) = 4K sin²(θ/2).
* `domain_wall`: for every temperature t = k_BT > 0 there is a chain length N with 2J − t·log N < 0.
  This is the energy–entropy estimate of the article, not a proof that the 1D Ising model has no order.
* `ising_correlation`: 0.7616¹⁰ is between 0.065 and 0.066 (tanh 1 is entered as a number).
* `copper_kF`, `copper_EF`: with n = 8.491·10²⁸ m⁻³, k_F = 1.360·10¹⁰ m⁻¹ cubed brackets 3π²n to 0.2%,
  and ħ²k_F²/2m_e is between 7.0 and 7.1 eV (h, m_e from WikiPhysics.Basic).
* `lorenz_within_error_bar`: (π²/3)(k_B/e)² lies in (2.35 ± 0.12)·10⁻⁸ W Ω K⁻². The central value for gold at
  0 °C is the textbook value; the 5% bar is ours.
* `von_klitzing`, `flux_quantum`: h/e² and h/2e from the exact SI constants.
-/

namespace WikiPhysics.CondensedMatterPhysics

noncomputable section

open Real

def F (a b t m : ℝ) : ℝ := a * t * m ^ 2 + b * m ^ 4

/-- With t = T − T_c < 0, every m satisfies F ≥ −a²t²/4b, with equality at m² = −at/2b. -/
theorem landau_min (a b t m : ℝ) (hb : 0 < b) : -(a ^ 2 * t ^ 2) / (4 * b) ≤ F a b t m := by
  unfold F
  rw [div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg (2 * b * m ^ 2 + a * t)]

theorem landau_energy (a b t m : ℝ) (hb : 0 < b) (h : 2 * b * m ^ 2 = -(a * t)) :
    F a b t m * (4 * b) = -(a ^ 2 * t ^ 2) := by
  unfold F
  have e : (a * t * m ^ 2 + b * m ^ 4) * (4 * b)
      = 2 * (a * t) * (2 * b * m ^ 2) + (2 * b * m ^ 2) ^ 2 := by ring
  rw [e, h]; ring

theorem landau_example :
    (1 : ℝ) * (1 - 0.75) / (2 * 0.5) = 0.5 ^ 2 ∧ (1 : ℝ) * (1 - 0.99) / (2 * 0.5) = 0.1 ^ 2 := by
  constructor <;> norm_num

theorem chain_dispersion (K x : ℝ) : K * (2 - 2 * Real.cos x) = 4 * K * Real.sin (x / 2) ^ 2 := by
  have h1 : Real.cos x = 2 * Real.cos (x / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; congr 1; ring
  have h2 := Real.sin_sq_add_cos_sq (x / 2)
  rw [h1]
  linear_combination (-4 * K) * h2

theorem domain_wall (J t : ℝ) (ht : 0 < t) : ∃ N : ℕ, 2 * J - t * Real.log N < 0 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (2 * J / t))
  refine ⟨N, ?_⟩
  have h1 : 2 * J / t < Real.log N := by
    rw [Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) hN)]; exact hN
  rw [div_lt_iff₀ ht] at h1
  linarith

theorem ising_correlation : (0.065 : ℝ) < 0.7616 ^ 10 ∧ (0.7616 : ℝ) ^ 10 < 0.066 := by
  constructor <;> norm_num

theorem copper_kF :
    (1.359 : ℝ) ^ 3 < 3 * π ^ 2 * 0.08491 ∧ 3 * π ^ 2 * 0.08491 < (1.361 : ℝ) ^ 3 := by
  have p1 : (3.1415 : ℝ) < π := by have := Real.pi_gt_d4; linarith
  have p2 : π < 3.1416 := Real.pi_lt_d4
  have q1 : (9.869 : ℝ) < π ^ 2 := by nlinarith
  have q2 : π ^ 2 < (9.870 : ℝ) := by nlinarith
  constructor
  · have : (1.359 : ℝ) ^ 3 < 3 * 9.869 * 0.08491 := by norm_num
    linarith
  · have : 3 * 9.870 * 0.08491 < (1.361 : ℝ) ^ 3 := by norm_num
    linarith

/-- E_F·2m_e·e = ħ²k_F²: between 7.0 and 7.1 eV. ħ is entered as 1.054571817·10⁻³⁴ J s. -/
theorem copper_EF :
    7.0 * (2 * m_e * e) < (1.054571817e-34 * 1.360e10) ^ 2 ∧
      (1.054571817e-34 * 1.360e10) ^ 2 < 7.1 * (2 * m_e * e) := by
  obtain ⟨a, b⟩ := m_e_bar
  unfold e
  constructor
  · calc 7.0 * (2 * m_e * 1.602176634e-19) ≤ 7.0 * (2 * 9.1093837167e-31 * 1.602176634e-19) := by
          have : (0 : ℝ) < 1.602176634e-19 := by norm_num
          nlinarith
      _ < _ := by norm_num
  · calc (1.054571817e-34 * 1.360e10 : ℝ) ^ 2 < 7.1 * (2 * 9.1093837111e-31 * 1.602176634e-19) := by norm_num
      _ ≤ 7.1 * (2 * m_e * 1.602176634e-19) := by
          have : (0 : ℝ) < 1.602176634e-19 := by norm_num
          nlinarith

/-- Lorenz number of gold at 0 °C, in 10⁻⁸ W Ω K⁻². -/
axiom lorenzGold : ℝ
axiom lorenzGold_bar : 2.35 - 0.12 ≤ lorenzGold ∧ lorenzGold ≤ 2.35 + 0.12

theorem lorenz_within_error_bar :
    2.35 - 0.12 ≤ π ^ 2 / 3 * (kB / e) ^ 2 * 100000000 ∧
      π ^ 2 / 3 * (kB / e) ^ 2 * 100000000 ≤ 2.35 + 0.12 := by
  have p1 : (3.1415 : ℝ) < π := by have := Real.pi_gt_d4; linarith
  have p2 : π < 3.1416 := Real.pi_lt_d4
  have q1 : (9.869 : ℝ) < π ^ 2 := by nlinarith
  have q2 : π ^ 2 < (9.870 : ℝ) := by nlinarith
  have r1 : (0.742 : ℝ) < (kB / e) ^ 2 * 100000000 := by unfold kB e; norm_num
  have r2 : (kB / e) ^ 2 * 100000000 < (0.743 : ℝ) := by unfold kB e; norm_num
  have eq : π ^ 2 / 3 * (kB / e) ^ 2 * 100000000 = π ^ 2 * ((kB / e) ^ 2 * 100000000) / 3 := by ring
  rw [eq]
  constructor <;> nlinarith

theorem von_klitzing : (25812.807 : ℝ) < h / e ^ 2 ∧ h / e ^ 2 < 25812.808 := by
  unfold h e; constructor <;> norm_num

theorem flux_quantum : (2.0678e-15 : ℝ) < h / (2 * e) ∧ h / (2 * e) < 2.0679e-15 := by
  unfold h e; constructor <;> norm_num

end

end WikiPhysics.CondensedMatterPhysics
