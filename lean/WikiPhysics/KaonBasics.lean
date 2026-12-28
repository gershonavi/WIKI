import WikiPhysics.Basic

/-!
# Kaon — קאון

Masses in MeV, times in units given in each statement.

* `mass_difference`: m(K⁰) − m(K⁺) = 3.93 ± 0.03 from the two measured masses.
* `threshold`: 767 < T_π < 769 MeV for π⁻ p → K⁰ Λ; `parity`; `strangeness`.
* `delta_I_half`: the ratio of rates 669; `lifetime_ratio`: 571; `mean_paths`.
* `oscillation_sum`, `oscillation_start`: with s = e^{−Γ_S t}, l = e^{−Γ_L t}, x the interference term.
* `muon_momentum`; `leptonic_ratio`: 2.568e-5 < R < 2.570e-5 without radiative correction.

**Experimental axioms, all with published bars:** the masses 493.677 ± 0.016 and 497.611 ± 0.013; the phase φ₊₋ = 43.4° ± 0.5°
(PDG 2024, without assuming CPT), entered as tan φ between tan 42.9° > 0.9292 and tan 43.9° < 0.9624 (converted outside Lean, rounded outwards);
R_K = (2.488 ± 0.010)·10⁻⁵ (NA62 2013).
* `phase_within_error_bar`: 2Δm/(Γ_S − Γ_L) with Δm = 0.5289, τ_S = 0.89564, τ_L = 511.6 (10¹⁰ s⁻¹ and 10⁻¹⁰ s).
* `leptonic_two_sigma`: with the radiative correction −3.6 % the prediction is outside one and inside two standard deviations.

**From memory:** the masses of π, p, Λ, e, μ and the radiative correction.
-/

namespace WikiPhysics.KaonBasics

noncomputable section

axiom mKp : ℝ
axiom mKp_bar : (pm 493.677 0.016).mem mKp
axiom mK0 : ℝ
axiom mK0_bar : (pm 497.611 0.013).mem mK0
/-- tan φ₊₋ -/
axiom tanPhi : ℝ
axiom tanPhi_bar : (0.9292 : ℝ) ≤ tanPhi ∧ tanPhi ≤ 0.9624
/-- in units of 10⁻⁵ -/
axiom RK : ℝ
axiom RK_bar : (pm 2.488 0.010).mem RK

theorem mass_difference : (3.90 : ℝ) < mK0 - mKp ∧ mK0 - mKp < 3.97 := by
  obtain ⟨a1, a2⟩ := mKp_bar
  obtain ⟨b1, b2⟩ := mK0_bar
  dsimp only [pm] at a1 a2 b1 b2
  constructor <;> linarith

theorem strangeness : (0 : ℤ) + 0 = 1 + (-1) := by norm_num

theorem parity : (-1 : ℤ) ^ 2 = 1 ∧ (-1 : ℤ) ^ 3 = -1 := by norm_num

/-- from (E + m_p)² − p² = M² and E² − p² = m_π² -/
theorem threshold_formula (E p mp mpi M : ℝ) (hm : mp ≠ 0) (h1 : (E + mp) ^ 2 - p ^ 2 = M ^ 2) (h2 : E ^ 2 - p ^ 2 = mpi ^ 2) :
    E - mpi = (M ^ 2 - (mpi + mp) ^ 2) / (2 * mp) := by
  rw [eq_div_iff (mul_ne_zero two_ne_zero hm)]
  linear_combination h1 - h2

theorem threshold : (767 : ℝ) < ((1115.683 + 497.611) ^ 2 - (139.570 + 938.272) ^ 2) / (2 * 938.272) ∧
    ((1115.683 + 497.611 : ℝ) ^ 2 - (139.570 + 938.272) ^ 2) / (2 * 938.272) < 769 := by constructor <;> norm_num

theorem delta_I_half : (669 : ℝ) < (1 / 8.954e-11) / (0.2066 / 1.238e-8) ∧ (1 / 8.954e-11 : ℝ) / (0.2066 / 1.238e-8) < 670 := by
  constructor <;> norm_num

theorem lifetime_ratio : (571 : ℝ) < 5.116e-8 / 8.954e-11 ∧ (5.116e-8 : ℝ) / 8.954e-11 < 572 := by constructor <;> norm_num

/-- γβ = 20.07 at 10 GeV: (γβ)² = γ² − 1 -/
theorem mean_paths : (20.07 : ℝ) ^ 2 < (10000 / 497.611) ^ 2 - 1 ∧ (10000 / 497.611 : ℝ) ^ 2 - 1 < 20.08 ^ 2 ∧
    (0.538 : ℝ) < 20.07 * (299792458 * 8.954e-11) ∧ (20.08 : ℝ) * (299792458 * 8.954e-11) < 0.540 ∧
    (307 : ℝ) < 20.07 * (299792458 * 5.116e-8) ∧ (20.08 : ℝ) * (299792458 * 5.116e-8) < 309 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

theorem oscillation_sum (s l x : ℝ) : (s + l - 2 * x) / 4 + (s + l + 2 * x) / 4 = (s + l) / 2 := by ring

theorem oscillation_start : ((1 : ℝ) + 1 - 2 * 1) / 4 = 0 ∧ ((1 : ℝ) + 1 + 2 * 1) / 4 = 1 := by norm_num

theorem release : (497.611 : ℝ) - 3 * 134.977 < 93 ∧ (218 : ℝ) < 497.611 - 2 * 139.570 := by constructor <;> norm_num

theorem muon_momentum : (235.5 : ℝ) < (493.677 ^ 2 - 105.6583755 ^ 2) / (2 * 493.677) ∧
    ((493.677 : ℝ) ^ 2 - 105.6583755 ^ 2) / (2 * 493.677) < 235.6 := by constructor <;> norm_num

/-- 2Δm/(Γ_S − Γ_L) -/
def tanSW : ℝ := 2 * 0.5289 / (1 / 0.89564 - 1 / 511.6)

theorem tanSW_value : (0.949 : ℝ) < tanSW ∧ tanSW < 0.950 := by unfold tanSW; constructor <;> norm_num

theorem phase_within_error_bar : (0.9292 : ℝ) ≤ tanSW ∧ tanSW ≤ 0.9624 := by
  obtain ⟨a, b⟩ := tanSW_value
  constructor <;> linarith

theorem phase_difference : |tanSW - tanPhi| < 0.03 := by
  obtain ⟨a, b⟩ := tanSW_value
  obtain ⟨c1, c2⟩ := tanPhi_bar
  rw [abs_lt]; constructor <;> linarith

/-- in units of 10⁻⁵ -/
def ratioTree : ℝ := 1e5 * (0.51099895 / 105.6583755) ^ 2 * ((493.677 ^ 2 - 0.51099895 ^ 2) / (493.677 ^ 2 - 105.6583755 ^ 2)) ^ 2

theorem leptonic_ratio : (2.568 : ℝ) < ratioTree ∧ ratioTree < 2.570 := by unfold ratioTree; constructor <;> norm_num

theorem leptonic_two_sigma : ratioTree * (1 - 0.036) < 2.488 - 0.010 ∧ (2.488 : ℝ) - 0.020 < ratioTree * (1 - 0.036) := by
  obtain ⟨a, b⟩ := leptonic_ratio
  constructor <;> linarith

theorem asymmetric_time_five : (0.27 : ℝ) < (0.0067 + 0.9913 + 0.1173) / 4 ∧ (0.0067 + 0.9913 + 0.1173 : ℝ) / 4 < 0.28 := by constructor <;> norm_num

end

end WikiPhysics.KaonBasics
