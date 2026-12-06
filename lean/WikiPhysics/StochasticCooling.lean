import WikiPhysics.Basic

/-!
# Stochastic cooling — worked numbers

* the sample identity: subtracting g × (sample mean) from every particle of a sample of n
  lowers Σx² by exactly (2g − g²)·n·x̄²;
* the numerical example (3, −1, 2, 0) → Σx² from 14 to 10 at g = 1;
* optimum gain with mixing and noise: 2g − g²K ≤ 1/K, with equality at g = 1/K;
* the Fermilab debuncher sample size N/(2WT) and the ideal rate 2W/N;
* the antiproton stack: τ = N/(2W) = 300 s for N = 6 × 10¹¹, W = 1 GHz;
* the optical bandwidth ratio 19 THz / 8 GHz;
* BASE (2022), on antiprotons delivered by the stochastically cooled Antiproton Decelerator:
  |(q/m)_p̄ / (q/m)_p| = 1.000 000 000 003 ± 0.000 000 000 016. CPT (exact 1) is inside the bar;
  forgetting that the comparison ion H⁻ carries two electrons (ratio 1 + 2mₑ/m_p − binding) is excluded.
-/

namespace WikiPhysics.StochasticCooling

open Finset in
/-- One kick on one sample: Σ(xᵢ − g·m)² = Σxᵢ² − (2g − g²)·n·m², when Σxᵢ = n·m. -/
theorem sample_identity (n : ℕ) (x : Fin n → ℝ) (g m : ℝ) (hm : ∑ i, x i = n * m) :
    ∑ i, (x i - g * m) ^ 2 = ∑ i, x i ^ 2 - (2 * g - g ^ 2) * n * m ^ 2 := by
  have h : ∀ i, (x i - g * m) ^ 2 = x i ^ 2 - (2 * g * m) * x i + g ^ 2 * m ^ 2 := fun i => by ring
  simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, hm]
  ring

/-- The worked example: (3, −1, 2, 0), mean 1, kick g = 1 → (2, −2, 1, −1); Σx² 14 → 10. -/
theorem example_sample :
    (3:ℝ)^2 + (-1)^2 + 2^2 + 0^2 = 14 ∧ (2:ℝ)^2 + (-2)^2 + 1^2 + (-1)^2 = 10 ∧
    (14:ℝ) - (2*1 - 1^2) * 4 * 1^2 = 10 := by
  norm_num

/-- Gain with mixing + noise factor K > 0: the rate factor 2g − g²K never exceeds 1/K … -/
theorem optimum_gain (g K : ℝ) (hK : 0 < K) : 2 * g - g ^ 2 * K ≤ 1 / K := by
  rw [le_div_iff₀ hK]; nlinarith [sq_nonneg (g * K - 1)]

/-- … and reaches it at g = 1/K. -/
theorem optimum_attained (K : ℝ) (hK : 0 < K) : 2 * (1 / K) - (1 / K) ^ 2 * K = 1 / K := by
  field_simp; ring

/-- Fermilab debuncher: N = 10⁸, W = 4 GHz, T = 1.695 μs: N_s = N/(2WT) ∈ (7374, 7375). -/
theorem debuncher_sample : (7374 : ℝ) < 1e8 / (2 * 4e9 * 1.695e-6) ∧ 1e8 / (2 * 4e9 * 1.695e-6) < 7375 := by
  have h : (2 * 4e9 * 1.695e-6 : ℝ) = 13560 := by norm_num
  rw [h]; constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

/-- Ideal rate 2W/N = 80 s⁻¹ for the same numbers. -/
theorem debuncher_rate : 2 * (4e9 : ℝ) / 1e8 = 80 := by norm_num

/-- A dense stack: N = 6 × 10¹¹, W = 1 GHz ⇒ τ = N/(2W) = 300 s. -/
theorem stack_time : (6e11 : ℝ) / (2 * 1e9) = 300 := by norm_num

/-- Optical stochastic cooling at IOTA: 19 THz against an 8 GHz microwave system, ≈ 2400×. -/
theorem osc_ratio : (19e12 : ℝ) / 8e9 = 2375 := by norm_num

/-- BASE 2022: |R| = 1.000 000 000 003 (16). -/
axiom R_exp : ℝ
axiom R_measured : (pm 1.000000000003 0.000000000016).mem R_exp

/-- CPT invariance predicts exactly 1: inside the bar. -/
theorem cpt_within_error_bar : (pm 1.000000000003 0.000000000016).mem 1 := by
  constructor <;> norm_num

/-- The H⁻ ion / proton mass ratio: 1 + 2mₑ/m_p − (13.598434 + 0.754195) eV / 938.27208816 MeV. -/
noncomputable def hminus : ℝ := 1 + 2 / 1836.15267343 - (13.598434 + 0.754195) / 938.27208816e6

theorem hminus_value : (1.0010892187 : ℝ) < hminus ∧ hminus < 1.0010892188 := by
  unfold hminus; constructor <;> norm_num

/-- Comparing the antiproton with H⁻ without correcting for the two electrons is excluded. -/
theorem uncorrected_excluded : ¬ (pm 1.000000000003 0.000000000016).mem hminus := by
  unfold hminus; rintro ⟨h1, h2⟩; revert h1 h2; norm_num

end WikiPhysics.StochasticCooling
