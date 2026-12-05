import WikiPhysics.Basic

/-!
# Linear particle accelerator

Checks for the Hebrew article "מאיץ חלקיקים קווי":

* output energy after N gaps at peak voltage V: `E = qNV`; Widerøe's two gaps at 25 kV give 50 keV for a
  singly charged ion — twice what one pass gives;
* non-relativistic drift tubes: after n gaps `v_n = √(2nqV/m)`, so with tube length `L_n = v_n/(2f)`
  the ratio `L_n² / L_1² = n` (lengths grow as `√n`);
* speeds: a 6 MeV electron has β = 0.9969 (Hansen's constant-velocity structure), a 31.5 MeV proton
  β = 0.2528 (Alvarez);
* SLAC: 50 GeV over 3.2 km is an average gradient of 15.6 MeV/m;
* synchrotron radiation `U[GeV] = 88.46 × 10⁻⁶ E⁴/ρ`: LEP at 104.5 GeV with ρ ≈ 3.1 km loses 3.4 GeV per turn,
  and doubling E multiplies the loss by 16.
-/

namespace WikiPhysics.LinearAccelerator

theorem output_energy (q N V : ℝ) : q * N * V = N * (q * V) := by ring

theorem wideroe : (1 : ℝ) * 2 * 25 = 50 := by norm_num

theorem drift_ratio (n q V m : ℝ) (hq : 0 ≤ q * V / m) (hn : 0 ≤ n) (hpos : 0 < 2 * q * V / m) :
    Real.sqrt (2 * n * q * V / m) ^ 2 / Real.sqrt (2 * 1 * q * V / m) ^ 2 = n := by
  have h1 : 0 ≤ 2 * n * q * V / m := by
    have : 2 * n * q * V / m = 2 * n * (q * V / m) := by ring
    rw [this]; positivity
  rw [Real.sq_sqrt h1, Real.sq_sqrt (by linarith)]
  have hne : 2 * 1 * q * V / m ≠ 0 := by
    have : 2 * 1 * q * V / m = 2 * q * V / m := by ring
    rw [this]; exact hpos.ne'
  rw [show 2 * n * q * V / m = n * (2 * 1 * q * V / m) by ring, mul_div_assoc, div_self hne, mul_one]

noncomputable def beta (T mc2 : ℝ) : ℝ := Real.sqrt (1 - 1 / (1 + T / mc2) ^ 2)

theorem electron_6MeV : 0.9969 < beta 6 0.51099895 ∧ beta 6 0.51099895 < 0.9970 := by
  unfold beta
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem proton_31MeV : 0.2527 < beta 31.5 938.272 ∧ beta 31.5 938.272 < 0.2529 := by
  unfold beta
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem slac_gradient : (50000 : ℝ) / 3200 = 15.625 := by norm_num

theorem lep_loss : 3.40 < 88.46e-6 * (104.5 : ℝ) ^ 4 / 3100 ∧ 88.46e-6 * (104.5 : ℝ) ^ 4 / 3100 < 3.41 := by
  constructor <;> norm_num

theorem loss_scaling (E ρ : ℝ) : 88.46e-6 * (2 * E) ^ 4 / ρ = 16 * (88.46e-6 * E ^ 4 / ρ) := by ring

end WikiPhysics.LinearAccelerator
