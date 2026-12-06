import WikiPhysics.Basic

/-!
# Phases of ice (פאזות של קרח)

* **Pauling's residual entropy.** Counting proton arrangements that obey the ice rules gives (3/2)^N states,
  so S₀ = R ln(3/2). From 2¹² < (3/2)¹²·… we get 7/12·ln 2 < ln(3/2) < 3/5·ln 2, hence
  3.36 < R ln(3/2) < 3.46 J mol⁻¹ K⁻¹.
* Measured (Giauque & Stout 1936): S₀ = 3.4 ± 0.1 J mol⁻¹ K⁻¹. Pauling's value and Nagle's series value
  R ln 1.50685 are inside; perfect order (S₀ = 0), independent orientations (R ln 6) and "one free bit per
  bond" (R ln 4) are excluded.
* **Hexagonal ring.** The transfer matrix T = [[2,1],[1,2]] around a six-membered ring gives
  tr T⁶ = 3⁶ + 1 = 730 arrangements, against the naive 6⁶/2⁶ = 729.
  Refined Pauling: 1.5·(730/729)² ∈ (1.5041, 1.5042).
* **Floating.** Measured ρ(Ih, 0 °C) = 916.7 ± 0.5 kg/m³ (the ±0.5 is our estimate of the spread between
  sources). The submerged fraction ρ_ice/ρ_water lies in (0.916, 0.918).
* **Curvature of the melting curve.** The Ih–III–liquid triple point is at 251.165 K (±0.1 K, our
  conservative error bar). A straight Clapeyron line from 273.16 K, with the slope measured at 0 °C,
  predicts about 257.6 K at 209.9 MPa: excluded. A pressure-independent melting point is excluded too.
* Tetrahedral geometry: cos θ = −1/3 between (1,1,1) and (1,−1,−1).
-/

namespace WikiPhysics.PhasesOfIce

open Real

theorem R_bounds : (8.3144 : ℝ) < R ∧ R < 8.3145 := by
  unfold R kB NA; constructor <;> norm_num

theorem log_three_halves_lower : 7 / 12 * Real.log 2 < Real.log (3 / 2) := by
  have h : Real.log ((2 : ℝ) ^ 7) < Real.log ((3 / 2 : ℝ) ^ 12) := Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

theorem log_three_halves_upper : Real.log (3 / 2) < 3 / 5 * Real.log 2 := by
  have h : Real.log ((3 / 2 : ℝ) ^ 5) < Real.log ((2 : ℝ) ^ 3) := Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

/-- Pauling's residual entropy, J mol⁻¹ K⁻¹. -/
noncomputable def pauling : ℝ := R * Real.log (3 / 2)

/-- Nagle's series value, J mol⁻¹ K⁻¹. -/
noncomputable def nagle : ℝ := R * Real.log 1.50685

axiom residualEntropy : ℝ
axiom residualEntropy_bar : (pm 3.4 0.1).mem residualEntropy

theorem pauling_bounds : (3.36 : ℝ) < pauling ∧ pauling < 3.46 := by
  obtain ⟨hR1, hR2⟩ := R_bounds
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have a := log_three_halves_lower
  have b := log_three_halves_upper
  have hl : (0.4043 : ℝ) < Real.log (3 / 2) := by linarith
  have hu : Real.log (3 / 2) < (0.4159 : ℝ) := by linarith
  have h0 : (0 : ℝ) ≤ Real.log (3 / 2) := Real.log_nonneg (by norm_num)
  have m1 : (8.3144 : ℝ) * 0.4043 ≤ R * Real.log (3 / 2) :=
    mul_le_mul hR1.le hl.le (by norm_num) (by linarith)
  have m2 : R * Real.log (3 / 2) ≤ (8.3145 : ℝ) * 0.4159 :=
    mul_le_mul hR2.le hu.le h0 (by norm_num)
  unfold pauling
  constructor <;> nlinarith

theorem pauling_within_error_bar : (pm 3.4 0.1).mem pauling := by
  obtain ⟨h1, h2⟩ := pauling_bounds
  constructor
  · show (3.4 : ℝ) - 0.1 ≤ pauling; linarith
  · show pauling ≤ (3.4 : ℝ) + 0.1; linarith

theorem nagle_within_error_bar : (pm 3.4 0.1).mem nagle := by
  obtain ⟨hR1, hR2⟩ := R_bounds
  have l2 := Real.log_two_lt_d9
  have l1 := Real.log_two_gt_d9
  have a := log_three_halves_lower
  have hge : Real.log (3 / 2) ≤ Real.log 1.50685 := Real.log_le_log (by norm_num) (by norm_num)
  have hup : Real.log ((1.50685 : ℝ) ^ 5) < Real.log ((2 : ℝ) ^ 3) := Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hup
  push_cast at hup
  have hl : (0.4043 : ℝ) < Real.log 1.50685 := by linarith
  have hu : Real.log 1.50685 < (0.4159 : ℝ) := by linarith
  have h0 : (0 : ℝ) ≤ Real.log 1.50685 := by linarith
  have m1 : (8.3144 : ℝ) * 0.4043 ≤ R * Real.log 1.50685 :=
    mul_le_mul hR1.le hl.le (by norm_num) (by linarith)
  have m2 : R * Real.log 1.50685 ≤ (8.3145 : ℝ) * 0.4159 :=
    mul_le_mul hR2.le hu.le h0 (by norm_num)
  unfold nagle
  constructor
  · show (3.4 : ℝ) - 0.1 ≤ R * Real.log 1.50685; nlinarith
  · show R * Real.log 1.50685 ≤ (3.4 : ℝ) + 0.1; nlinarith

theorem perfect_order_excluded : ¬ (pm 3.4 0.1).mem 0 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem log_four_lower : (1.38 : ℝ) < Real.log 4 := by
  have l1 := Real.log_two_gt_d9
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith

theorem one_bit_per_bond_excluded : ¬ (pm 3.4 0.1).mem (R * Real.log 4) := by
  rintro ⟨_, h2⟩
  obtain ⟨hR1, _⟩ := R_bounds
  have h4 := log_four_lower
  have m : (8.3144 : ℝ) * 1.38 ≤ R * Real.log 4 := mul_le_mul hR1.le h4.le (by norm_num) (by linarith)
  have : R * Real.log 4 ≤ (3.4 : ℝ) + 0.1 := h2
  linarith

theorem independent_orientations_excluded : ¬ (pm 3.4 0.1).mem (R * Real.log 6) := by
  rintro ⟨_, h2⟩
  obtain ⟨hR1, _⟩ := R_bounds
  have h4 := log_four_lower
  have h46 : Real.log 4 < Real.log 6 := Real.log_lt_log (by norm_num) (by norm_num)
  have m : (8.3144 : ℝ) * 1.38 ≤ R * Real.log 6 := mul_le_mul hR1.le (by linarith) (by norm_num) (by linarith)
  have : R * Real.log 6 ≤ (3.4 : ℝ) + 0.1 := h2
  linarith

/-! ## The hexagonal ring -/

/-- Entries (diagonal, off-diagonal) of T^n for T = [[2,1],[1,2]]. -/
def hexPow : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | n + 1 => ((2 * (hexPow n).1 + (hexPow n).2), ((hexPow n).1 + 2 * (hexPow n).2))

theorem hex_ring_trace : 2 * (hexPow 6).1 = 730 := by decide

theorem hex_closed_form : (3 : ℕ) ^ 6 + 1 = 730 := by norm_num

theorem hex_naive : (6 : ℚ) ^ 6 / 2 ^ 6 = 729 := by norm_num

theorem refined_pauling : (1.5041 : ℝ) < 1.5 * (730 / 729) ^ 2 ∧ 1.5 * (730 / 729) ^ 2 < (1.5042 : ℝ) := by
  norm_num

/-! ## Floating ice -/

axiom rhoIce : ℝ
axiom rhoIce_bar : (pm 916.7 0.5).mem rhoIce

theorem submerged_fraction (ρ : ℝ) (h : (pm 916.7 0.5).mem ρ) : 0.916 < ρ / 999.84 ∧ ρ / 999.84 < 0.918 := by
  obtain ⟨h1, h2⟩ := h
  have h1' : (916.7 : ℝ) - 0.5 ≤ ρ := h1
  have h2' : ρ ≤ (916.7 : ℝ) + 0.5 := h2
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

/-! ## The Ih–III–liquid triple point -/

axiom tripleIhIII : ℝ
axiom tripleIhIII_bar : (pm 251.165 0.1).mem tripleIhIII

/-- Straight Clapeyron line from the triple point, slope T·Δv/L at 0 °C, evaluated at 209.9 MPa. -/
noncomputable def linearMelting : ℝ := 273.16 + 209.9e6 * (273.15 * (1 / 999.84 - 1 / 916.7) / 333550)

theorem linear_melting_bounds : (257.4 : ℝ) < linearMelting ∧ linearMelting < 257.8 := by
  unfold linearMelting; constructor <;> norm_num

theorem linear_clapeyron_excluded : ¬ (pm 251.165 0.1).mem linearMelting := by
  rintro ⟨_, h2⟩
  have := linear_melting_bounds.1
  have h2' : linearMelting ≤ (251.165 : ℝ) + 0.1 := h2
  linarith

theorem pressure_independent_excluded : ¬ (pm 251.165 0.1).mem 273.16 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-! ## Tetrahedral angle -/

theorem tetrahedral_cos : ((1 : ℝ) * 1 + 1 * (-1) + 1 * (-1)) / (1 * 1 + 1 * 1 + 1 * 1) = -1 / 3 := by norm_num

end WikiPhysics.PhasesOfIce
