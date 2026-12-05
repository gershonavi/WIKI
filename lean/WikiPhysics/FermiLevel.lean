import WikiPhysics.Basic

/-!
# Fermi level

Checks for the Hebrew article "רמת פרמי":

* Fermi–Dirac: `f(μ) = 1/2`, and `f(μ + x) + f(μ - x) = 1` (particle–hole symmetry);
* a voltmeter reads `V_A - V_B = (μ_A - μ_B)/(-e)`; moving `dN` electrons from A to B changes the
  free energy by `(μ_B - μ_A) dN`, so the flow stops when the Fermi levels are equal;
* intrinsic semiconductor: `N_C e^{-(E_C-μ)/kT} = N_V e^{-(μ-E_V)/kT}` gives
  `μ = (E_C + E_V)/2 + (kT/2) ln(N_V/N_C)`;
* n-type silicon at 300 K with `N_D = 10¹⁶ cm⁻³`, `N_C = 2.8 × 10¹⁹ cm⁻³`: `E_C - μ = kT ln 2800`,
  between 0.204 and 0.207 eV (`kT = k_B · 300 K / e = 0.025852 eV` from the exact SI constants);
* built-in potential of a Si p–n junction with `N_A = N_D = 10¹⁶`, `n_i = 10¹⁰ cm⁻³`:
  `kT ln 10¹²` ≈ 0.714 V;
* the Sommerfeld temperature correction to μ of copper at 300 K is ≈ 10⁻⁵ of `E_F`;
* single-electron charging energy `e²/2C` of a 1 aF island: 0.080 eV, three times `kT` at 300 K;
* Volta potential between gold (5.1 eV) and aluminium (4.28 eV): 0.82 V.
-/

namespace WikiPhysics.FermiLevel

open WikiPhysics

/-! ## Fermi–Dirac distribution -/

noncomputable def fd (x : ℝ) : ℝ := 1 / (Real.exp x + 1)

theorem fd_at_mu : fd 0 = 1 / 2 := by
  norm_num [fd]

theorem particle_hole (x : ℝ) : fd x + fd (-x) = 1 := by
  unfold fd
  have h1 : 0 < Real.exp x := Real.exp_pos x
  have h1' : Real.exp x ≠ 0 := h1.ne'
  have h3 : Real.exp x + 1 ≠ 0 := by positivity
  have h4 : 1 + Real.exp x ≠ 0 := by positivity
  have h2 : Real.exp (-x) = 1 / Real.exp x := by rw [Real.exp_neg, one_div]
  rw [h2]
  field_simp <;> ring

/-! ## Voltage and equilibrium -/

theorem voltmeter (μA μB e : ℝ) (he : e ≠ 0) :
    (μA - μB) / (-e) * (-e) = μA - μB := by
  rw [div_mul_cancel₀ _ (neg_ne_zero.mpr he)]

/-- Free-energy change when `dN` electrons move from A to B. -/
theorem flow (μA μB dN : ℝ) (h : μB < μA) (hd : 0 < dN) : (μB - μA) * dN < 0 := by
  nlinarith

/-! ## Semiconductors -/

/-- Intrinsic case: equal electron and hole densities fix μ. -/
theorem intrinsic (Nc Nv Ec Ev μ kT : ℝ) (hc : 0 < Nc) (hv : 0 < Nv) (hk : kT ≠ 0)
    (h : Nc * Real.exp (-(Ec - μ) / kT) = Nv * Real.exp (-(μ - Ev) / kT)) :
    μ = (Ec + Ev) / 2 + kT / 2 * Real.log (Nv / Nc) := by
  have := congrArg Real.log h
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_mul hv.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp] at this
  rw [Real.log_div hv.ne' hc.ne']
  field_simp at this ⊢
  linarith

/-- `kT/e` at 300 K from the exact SI values of `k_B` and `e`. -/
theorem kT300 : 0.025851 < kB * 300 / e ∧ kB * 300 / e < 0.025853 := by
  constructor <;> norm_num [kB, e]

/-- `ln 2800 = 11 ln 2 + ln(2800/2048)`, with `1 - 2048/2800 ≤ ln(2800/2048) ≤ 2800/2048 - 1`. -/
theorem ln2800 : 7.893 < Real.log 2800 ∧ Real.log 2800 < 7.993 := by
  have h11 : Real.log ((2 : ℝ) ^ 11) = 11 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have hm : Real.log ((2 : ℝ) ^ 11 * (2800 / 2048)) = Real.log (2 ^ 11) + Real.log (2800 / 2048) :=
    Real.log_mul (by norm_num) (by norm_num)
  have e2 : (2 : ℝ) ^ 11 * (2800 / 2048) = 2800 := by norm_num
  rw [e2, h11] at hm
  have u1 : Real.log (2800 / 2048 : ℝ) ≤ 2800 / 2048 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have u2 : 1 - (2800 / 2048 : ℝ)⁻¹ ≤ Real.log (2800 / 2048) := Real.one_sub_inv_le_log_of_pos (by norm_num)
  have v1 : (2800 / 2048 : ℝ) - 1 < 0.3672 := by norm_num
  have v2 : (0.2685 : ℝ) < 1 - (2800 / 2048 : ℝ)⁻¹ := by norm_num
  have t1 := Real.log_two_gt_d9
  have t2 := Real.log_two_lt_d9
  rw [hm]; constructor <;> linarith

theorem n_type_offset : 0.204 < 0.025852 * Real.log 2800 ∧ 0.025852 * Real.log 2800 < 0.207 := by
  obtain ⟨h1, h2⟩ := ln2800
  constructor <;> nlinarith

/-- `ln 10¹² = 40 ln 2 + ln(10¹²/2⁴⁰)`; `kT ln 10¹² ≈ 0.714 V`. -/
theorem built_in : 0.713 < 0.025852 * Real.log (10 ^ 12) ∧ 0.025852 * Real.log (10 ^ 12) < 0.715 := by
  have h40 : Real.log ((2 : ℝ) ^ 40) = 40 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have hm : Real.log ((2 : ℝ) ^ 40 * (10 ^ 12 / 2 ^ 40)) =
      Real.log (2 ^ 40) + Real.log (10 ^ 12 / 2 ^ 40) := Real.log_mul (by norm_num) (by norm_num)
  have e2 : (2 : ℝ) ^ 40 * (10 ^ 12 / 2 ^ 40) = 10 ^ 12 := by norm_num
  rw [e2, h40] at hm
  have u1 : Real.log ((10 : ℝ) ^ 12 / 2 ^ 40) ≤ 10 ^ 12 / 2 ^ 40 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have u2 : 1 - ((10 : ℝ) ^ 12 / 2 ^ 40)⁻¹ ≤ Real.log (10 ^ 12 / 2 ^ 40) :=
    Real.one_sub_inv_le_log_of_pos (by positivity)
  have v1 : (10 : ℝ) ^ 12 / 2 ^ 40 - 1 < -0.09 := by norm_num
  have v2 : (-0.0996 : ℝ) < 1 - ((10 : ℝ) ^ 12 / 2 ^ 40)⁻¹ := by norm_num
  have t1 := Real.log_two_gt_d9
  have t2 := Real.log_two_lt_d9
  rw [hm]; constructor <;> nlinarith

/-! ## Metals and small systems -/

theorem sommerfeld_copper : Real.pi ^ 2 / 12 * (0.025852 / 7.0) ^ 2 < 1.2e-5 := by
  have := Real.pi_lt_d2
  have hp := Real.pi_pos
  nlinarith

/-- `e²/(2C)` for `C = 1 aF`, in eV: `e/(2C)` volts. -/
theorem charging_energy : 0.080 < e / (2 * 1e-18) ∧ e / (2 * 1e-18) < 0.081 := by
  constructor <;> norm_num [e]

theorem volta : (5.1 : ℝ) - 4.28 = 0.82 := by norm_num

end WikiPhysics.FermiLevel
