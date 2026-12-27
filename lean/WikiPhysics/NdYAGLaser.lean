import WikiPhysics.Basic

/-!
# Nd:YAG laser — לייזר Nd:YAG

* `density_within_error_bar`: density of YAG from the cubic cell and the atomic masses, against 4.55 ± 0.03 g/cm³ (**our** bar);
* `wavelength_within_error_bar`: 10⁷/(11507 − 2110) nm against 1064.1 ± 0.5 nm (**our** bar; the level energies come from
  spectroscopy, so this is a consistency check);
* `ion_density`, `threshold`, `threshold_fraction`, `quantum_ratio`, `stored_energy`, `saturation_fluence`, `thermal`,
  `harmonics`: the worked numbers; the threshold uses ln 0.9 bracketed in `ln09`;
* `storage`: N = Rτ(1 − e^(−t/τ)) solves N' = R − N/τ.

Cross-section, lifetime and conductivity are tabulated inputs. **Not checked:** Q-switch dynamics, thermal lensing, efficiencies
quoted for real devices, or anything about safety.
-/

namespace WikiPhysics.NdYAGLaser

open Real

noncomputable section

def molar : ℝ := 3 * 88.906 + 5 * 26.982 + 12 * 15.999
def density : ℝ := 8 * molar * 1.66054 / 12.01 ^ 3

axiom density_meas : ℝ
axiom density_bar : 4.52 ≤ density_meas ∧ density_meas ≤ 4.58

theorem density_within_error_bar : 4.52 ≤ density ∧ density ≤ 4.58 ∧ |density - density_meas| < 0.04 := by
  have m := density_bar
  have h1 : 4.55 < density := by unfold density molar; norm_num
  have h2 : density < 4.555 := by unfold density molar; norm_num
  refine ⟨by linarith, by linarith, ?_⟩
  rw [abs_lt]; constructor <;> linarith [m.1, m.2]

def lam : ℝ := 1e7 / (11507 - 2110)

axiom lam_meas : ℝ
axiom lam_bar : 1063.6 ≤ lam_meas ∧ lam_meas ≤ 1064.6

theorem wavelength_within_error_bar : 1063.6 ≤ lam ∧ lam ≤ 1064.6 ∧ |lam - lam_meas| < 0.7 := by
  have m := lam_bar
  have h1 : 1064.1 < lam := by unfold lam; norm_num
  have h2 : lam < 1064.2 := by unfold lam; norm_num
  refine ⟨by linarith, by linarith, ?_⟩
  rw [abs_lt]; constructor <;> linarith [m.1, m.2]

theorem ion_density : (1.38e20 : ℝ) < 0.03 * (4.55 * 6.022e23 / 593.6) ∧
    (0.03 * (4.55 * 6.022e23 / 593.6) : ℝ) < 1.39e20 := by constructor <;> norm_num

theorem ln09 : 0.1039 < -Real.log (0.9 : ℝ) ∧ -Real.log (0.9 : ℝ) < 0.1070 := by
  have s : Real.log (0.9 : ℝ) = 2 * Real.log √0.9 := by
    rw [Real.log_sqrt (by norm_num)]; ring
  have h1 : (0.94868 : ℝ) < √0.9 := by apply Real.lt_sqrt_of_sq_lt; norm_num
  have h2 : √(0.9 : ℝ) < 0.94869 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have q : Real.log √(0.9 : ℝ) = 2 * Real.log √√(0.9 : ℝ) := by
    rw [Real.log_sqrt (Real.sqrt_nonneg _)]; ring
  have k1 : (0.97400 : ℝ) < √√(0.9 : ℝ) := by apply Real.lt_sqrt_of_sq_lt; linarith [show (0.97400 : ℝ) ^ 2 < 0.94868 by norm_num]
  have k2 : √√(0.9 : ℝ) < 0.97401 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith [show (0.94869 : ℝ) < 0.97401 ^ 2 by norm_num]
  have p : 0 < √√(0.9 : ℝ) := by linarith
  have up := Real.log_le_sub_one_of_pos p
  have lo := Real.one_sub_inv_le_log_of_pos p
  have i : (√√(0.9 : ℝ))⁻¹ < 1.0267 := by
    rw [inv_lt_comm₀ p (by norm_num)]; linarith [show (1.0267 : ℝ)⁻¹ < 0.97400 by norm_num]
  constructor <;> linarith

/-- With ln-loss between 0.1039 and 0.107 the threshold inversion is within a few per cent of 4.5·10¹⁶. -/
theorem threshold (l : ℝ) (h : 0.1039 < l ∧ l < 0.1070) :
    (4.4e16 : ℝ) < (l + 0.02) / (2 * 2.8e-19 * 5) ∧ (l + 0.02) / (2 * 2.8e-19 * 5) < 4.6e16 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith [h.1]
  · rw [div_lt_iff₀ (by norm_num)]; linarith [h.2]

theorem threshold_fraction : (0.0003 : ℝ) < 4.5e16 / 1.38e20 ∧ (4.5e16 / 1.38e20 : ℝ) < 0.00033 := by constructor <;> norm_num

theorem quantum_ratio : (0.759 : ℝ) < 808 / 1064 ∧ (808 / 1064 : ℝ) < 0.76 := by constructor <;> norm_num

theorem stored_energy : (2.6 : ℝ) < 1e18 * 14 * 1.867e-19 ∧ (1e18 * 14 * 1.867e-19 : ℝ) < 2.62 := by constructor <;> norm_num

theorem saturation_fluence : (0.66 : ℝ) < 1.867e-19 / 2.8e-19 ∧ (1.867e-19 / 2.8e-19 : ℝ) < 0.67 := by constructor <;> norm_num

theorem thermal : 5.6 < 50 / (4 * π * 0.14 * 5) ∧ 50 / (4 * π * 0.14 * 5) < 5.7 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have p : 0 < 4 * π * 0.14 * 5 := by positivity
  constructor
  · rw [lt_div_iff₀ p]; linarith
  · rw [div_lt_iff₀ p]; linarith

theorem harmonics : (1064 / 2 : ℚ) = 532 ∧ (1064 / 4 : ℚ) = 266 ∧ (354.6 : ℚ) < 1064 / 3 ∧ (212.7 : ℚ) < 1064 / 5 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem storage (R τ t : ℝ) (hτ : τ ≠ 0) :
    HasDerivAt (fun s => R * τ * (1 - Real.exp (-(s / τ)))) (R - R * τ * (1 - Real.exp (-(t / τ))) / τ) t := by
  have a : HasDerivAt (fun s : ℝ => -(s / τ)) (-(1 / τ)) t := ((hasDerivAt_id t).div_const τ).neg
  refine ((a.exp.const_sub 1).const_mul (R * τ)).congr_deriv ?_
  first | (field_simp; ring) | field_simp

end

end WikiPhysics.NdYAGLaser
