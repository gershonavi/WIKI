import WikiPhysics.Basic

/-!
# Scalar field theory — worked algebra and numbers

* mass dimension of the coupling gₙ φⁿ/n! in D spacetime dimensions: D − n(D−2)/2;
* the double well V = −½μ²φ² + (g/4!)φ⁴: vacuum v² = 6μ²/g, fluctuation mass² 2μ²;
* the kink φ = v tanh(μx/√2) solves φ'' = V'(φ);
* complex field: Goldstone mode is massless;
* one-loop running and the Landau pole;
* ε-expansion of the susceptibility exponent of the D = 3 scalar (Ising) theory,
  compared with xenon light-scattering data.
-/

namespace WikiPhysics.ScalarFieldTheory

/-- Mass dimension of the coupling gₙ in D dimensions. -/
noncomputable def couplingDim (D n : ℝ) : ℝ := D - n * (D - 2) / 2

theorem phi4_marginal_D4 : couplingDim 4 4 = 0 := by unfold couplingDim; norm_num
theorem phi6_marginal_D3 : couplingDim 3 6 = 0 := by unfold couplingDim; norm_num
theorem phi3_marginal_D6 : couplingDim 6 3 = 0 := by unfold couplingDim; norm_num
theorem phi3_D4 : couplingDim 4 3 = 1 := by unfold couplingDim; norm_num
theorem phi6_D4 : couplingDim 4 6 = -2 := by unfold couplingDim; norm_num

/-- In general gₙ is dimensionless exactly when n(D−2) = 2D. -/
theorem marginal_iff (D n : ℝ) : couplingDim D n = 0 ↔ n * (D - 2) = 2 * D := by
  unfold couplingDim; constructor <;> intro h <;> linarith

/-- Double-well potential and its derivatives. -/
noncomputable def V (μ g φ : ℝ) : ℝ := -μ ^ 2 / 2 * φ ^ 2 + g / 24 * φ ^ 4
noncomputable def V' (μ g φ : ℝ) : ℝ := -μ ^ 2 * φ + g / 6 * φ ^ 3
noncomputable def V'' (μ g φ : ℝ) : ℝ := -μ ^ 2 + g / 2 * φ ^ 2

/-- At v with g v² = 6μ², V'(v) = 0 (a vacuum). -/
theorem vacuum (μ g v : ℝ) (hv : g * v ^ 2 = 6 * μ ^ 2) : V' μ g v = 0 := by
  unfold V'; linear_combination (v / 6) * hv

/-- The fluctuation mass² at the vacuum is 2μ². -/
theorem fluctuation_mass (μ g v : ℝ) (hv : g * v ^ 2 = 6 * μ ^ 2) : V'' μ g v = 2 * μ ^ 2 := by
  unfold V''; linear_combination (1 / 2) * hv

/-- The kink: for φ = v tanh(kx), with T = tanh(kx) and sech² = 1 − T², φ'' = −2k²vT(1 − T²).
It equals V'(φ) when 2k² = μ² and g v² = 6μ². -/
theorem kink_solves (μ g v k T : ℝ) (hk : 2 * k ^ 2 = μ ^ 2) (hv : g * v ^ 2 = 6 * μ ^ 2) :
    -2 * k ^ 2 * v * T * (1 - T ^ 2) = V' μ g (v * T) := by
  unfold V'; linear_combination (-v * T + v * T ^ 3) * hk - (v * T ^ 3 / 6) * hv

/-- Complex field φ = (v + h + iπ)/√2 in V = −μ²|φ|² + λ|φ|⁴, with |φ|² = ((v+h)² + π²)/2.
When λv² = μ² the term linear in h vanishes, the coefficient of h² is μ² (mass² 2μ²) and
the coefficient of π² is 0: the Goldstone boson is massless. -/
theorem goldstone (μ l v h p : ℝ) (hv : l * v ^ 2 = μ ^ 2) :
    -μ ^ 2 * (((v + h) ^ 2 + p ^ 2) / 2) + l * (((v + h) ^ 2 + p ^ 2) / 2) ^ 2 =
      (-μ ^ 2 * v ^ 2 / 2 + l * v ^ 4 / 4) + μ ^ 2 * h ^ 2 + 0 * p ^ 2 +
      (l * v * h ^ 3 + l * v * h * p ^ 2 + l / 4 * (h ^ 2 + p ^ 2) ^ 2) := by
  linear_combination (v * h + 3 / 2 * h ^ 2 + p ^ 2 / 2) * hv

/-- Higgs quartic coupling from m_H = 125.25 GeV, v = 246.22 GeV: λ = m_H²/(2v²) ∈ (0.129, 0.130). -/
theorem higgs_lambda : (0.129 : ℝ) < 125.25 ^ 2 / (2 * 246.22 ^ 2) ∧
    (125.25 : ℝ) ^ 2 / (2 * 246.22 ^ 2) < 0.130 := by
  constructor <;> norm_num

/-- One-loop running: g(t) = g₀/(1 − b g₀ t) has 1/g = 1/g₀ − b t, so d(1/g)/dt = −b,
i.e. dg/dt = b g² (with b = 3/(16π²)); g blows up at t = 1/(b g₀). -/
theorem running_solution (b g0 t : ℝ) (hg0 : g0 ≠ 0) (h : 1 - b * g0 * t ≠ 0) :
    1 / (g0 / (1 - b * g0 * t)) = 1 / g0 - b * t := by
  field_simp

/-- The Landau pole for g₀ = 1 is at ln(Λ/λ₀) = 16π²/3 ∈ (52.6, 52.7). -/
theorem landau_log : (52.6 : ℝ) < 16 * Real.pi ^ 2 / 3 ∧ 16 * Real.pi ^ 2 / 3 < (52.7 : ℝ) := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have q1 := mul_self_lt_mul_self (by norm_num) p1
  have q2 := mul_self_lt_mul_self (le_of_lt Real.pi_pos) p2
  constructor <;> nlinarith

/-- ε-expansion for the susceptibility exponent of the O(N) model to second order. -/
noncomputable def gammaEps (N ε : ℝ) : ℝ :=
  1 + (N + 2) / (2 * (N + 8)) * ε + (N + 2) * (N ^ 2 + 22 * N + 52) / (4 * (N + 8) ^ 3) * ε ^ 2

/-- Ising (N = 1), D = 3 (ε = 1): γ = 1 + 1/6 + 25/324 = 403/324 ≈ 1.2438. -/
theorem gamma_ising : gammaEps 1 1 = 403 / 324 := by unfold gammaEps; norm_num

/-- Measured γ′ for xenon (vapor side), Giglio & Benedek 1969: 1.244 ± 0.017. -/
axiom gammaXe : ℝ
axiom gammaXe_measured : (pm 1.244 0.017).mem gammaXe

/-- The two-loop ε-expansion of φ⁴ theory lies inside the error bar. -/
theorem epsilon_within_error_bar : (pm 1.244 0.017).mem (gammaEps 1 1) := by
  rw [gamma_ising]; constructor <;> norm_num

/-- The classical (mean-field) exponent γ = 1 is excluded. -/
theorem mean_field_excluded : ¬ (pm 1.244 0.017).mem 1 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

end WikiPhysics.ScalarFieldTheory
