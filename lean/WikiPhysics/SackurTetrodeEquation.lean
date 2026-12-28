import WikiPhysics.Basic

/-!
# Sackur–Tetrode equation (משוואת סאקור–טטרודה)

**Experimental axiom:** Planck's constant extracted from the vapour pressure and heat of evaporation of mercury, divided
by the accepted value: `z = 1.003`, with errors 0.004 and 0.005 from the thermodynamic input (W. Grimus, "100th anniversary
of the Sackur–Tetrode equation", 2013). Adding them linearly to `± 0.009` is **our** choice.
* `planck_within_error_bar`: `z = 1`, the prediction of the equation, lies inside the bar;
* `wrong_constant_excluded`: with `3/2` in place of `5/2` the fit would need `z = e^{-1/3} < 0.75`, outside the bar.

Also:
* `argon_wavelength`: thermal wavelength of argon at 298.15 K, 15.99–16.00 pm;
* `argon_entropy`: with `V/(Nλ³) ≈ 1.0056 × 10⁷` the molar entropy is 154.8–154.9 J/(mol K);
* `extensive`: doubling `N` and `V` doubles the entropy (false without the `1/N!`, see `without_factorial`);
* `adiabat`: at fixed entropy `V/λ³` is constant.

Not checked: Stirling's approximation, the fit to the mercury data, and the figure.
* `energy_form`: with kT = 2U/(3N) the inverse square of the wavelength is 4πmU/(3Nh²); `mercury_balance` (tabulated heat of evaporation 59.1 kJ/mol, liquid entropy 75.9 and heat capacity 27.5 are rounded values from memory; the logarithms are inputs).
* `degenerate_electrons`: V/(Nλ³) for copper is below 1.5e-4.
* `nitrogen`: translational part 150.4 plus rotational part 41.1 against the tabulated 191.6 (rounded, from memory; the logarithms are inputs).
-/

namespace WikiPhysics.SackurTetrodeEquation

open WikiPhysics

noncomputable section

axiom z : ℝ
axiom z_measured : (pm 1.003 0.009).mem z

theorem planck_within_error_bar : (pm 1.003 0.009).mem (1 : ℝ) := by
  constructor
  · show (1.003 : ℝ) - 0.009 ≤ 1
    norm_num
  · show (1 : ℝ) ≤ 1.003 + 0.009
    norm_num

/-- `e^{1/3} ≥ 1 + 1/3`, hence `e^{-1/3} ≤ 3/4` -/
theorem wrong_constant_excluded : Real.exp (-(1 / 3)) < z := by
  have h1 : (1.003 : ℝ) - 0.009 ≤ z := z_measured.1
  have h2 : (1 / 3 : ℝ) + 1 ≤ Real.exp (1 / 3) := Real.add_one_le_exp _
  have h3 : Real.exp (-(1 / 3)) ≤ 3 / 4 := by
    rw [Real.exp_neg]
    have h4 : (4 / 3 : ℝ) ≤ Real.exp (1 / 3) := by linarith
    calc (Real.exp (1 / 3))⁻¹ ≤ (4 / 3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h4
      _ = 3 / 4 := by norm_num
  linarith

/-- entropy per `k`: `N (ln(V/(N λ³)) + 5/2)`; here `L = λ³` -/
def S (N V L : ℝ) : ℝ := N * (Real.log (V / (N * L)) + 5 / 2)

theorem extensive (N V L : ℝ) : S (2 * N) (2 * V) L = 2 * S N V L := by
  unfold S
  have : 2 * V / (2 * N * L) = V / (N * L) := by
    rw [mul_assoc, mul_div_mul_left _ _ two_ne_zero]
  rw [this]; ring

/-- without `1/N!`: `S' = N (ln(V/L) + 3/2)`; doubling gives an excess `2 N ln 2` -/
theorem without_factorial (N V L : ℝ) (hV : 0 < V) (hL : 0 < L) :
    2 * N * (Real.log (2 * V / L) + 3 / 2) - 2 * (N * (Real.log (V / L) + 3 / 2)) = 2 * N * Real.log 2 := by
  have e : 2 * V / L = 2 * (V / L) := by ring
  rw [e, Real.log_mul two_ne_zero (div_pos hV hL).ne']; ring

theorem adiabat (N V1 V2 L1 L2 : ℝ) (h : V1 / (N * L1) = V2 / (N * L2)) : S N V1 L1 = S N V2 L2 := by
  unfold S; rw [h]

/-- thermal wavelength of argon in pm: `λ² = h²/(2π m kT)` -/
theorem argon_wavelength (l : ℝ) (hl : 0 < l)
    (h : l ^ 2 * Real.pi = 6.62607015e-34 ^ 2 / (2 * 39.948 * 1.66053906892e-27 * 1.380649e-23 * 298.15) * 1e24) :
    (15.99 : ℝ) < l ∧ l < (16.00 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  norm_num at h
  constructor
  · by_contra hc
    push_neg at hc
    have h2 := pow_le_pow_left₀ hl.le hc 2
    nlinarith
  · by_contra hc
    push_neg at hc
    have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 16.00) hc 2
    nlinarith

theorem argon_ratio : (1.0055e7 : ℝ) < 1.380649e-23 * 298.15 / 1e5 / 15.997e-12 ^ 3 ∧
    1.380649e-23 * 298.15 / 1e5 / 15.997e-12 ^ 3 < (1.0056e7 : ℝ) := by
  constructor <;> norm_num

/-- `log (1.0056e7) = (7/3)·(10 log 2 + log (1000/1024)) + log 1.0056` -/
theorem argon_entropy : (154.8 : ℝ) < 8.314462618 * (Real.log 1.0056e7 + 5 / 2) ∧
    8.314462618 * (Real.log 1.0056e7 + 5 / 2) < (154.9 : ℝ) := by
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have t : 3 * Real.log 10 = 10 * Real.log 2 + Real.log (1000 / 1024) := by
    have a : (3 : ℝ) * Real.log 10 = Real.log (10 ^ 3) := by rw [Real.log_pow]; norm_num
    have b : (10 : ℝ) * Real.log 2 = Real.log (2 ^ 10) := by rw [Real.log_pow]; norm_num
    rw [a, b, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have u1 : Real.log (1000 / 1024) ≤ 1000 / 1024 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have u2 : 1 - (1000 / 1024 : ℝ)⁻¹ ≤ Real.log (1000 / 1024) := Real.one_sub_inv_le_log_of_pos (by norm_num)
  have v1 : Real.log 1.0056 ≤ 1.0056 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have v2 : 1 - (1.0056 : ℝ)⁻¹ ≤ Real.log 1.0056 := Real.one_sub_inv_le_log_of_pos (by norm_num)
  have e : Real.log 1.0056e7 = 7 * Real.log 10 + Real.log 1.0056 := by
    have a : (7 : ℝ) * Real.log 10 = Real.log (10 ^ 7) := by rw [Real.log_pow]; norm_num
    rw [a, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have u1' : Real.log (1000 / 1024) ≤ (-0.0234 : ℝ) := by
    refine le_trans u1 ?_
    norm_num
  have u2' : (-0.0241 : ℝ) ≤ Real.log (1000 / 1024) := by
    refine le_trans ?_ u2
    norm_num
  have v2' : (0.0055 : ℝ) ≤ Real.log 1.0056 := by
    refine le_trans ?_ v2
    norm_num
  have v1' : Real.log 1.0056 ≤ (0.0056 : ℝ) := by linarith
  rw [e]
  constructor <;> linarith

theorem energy_form (m U N h' : ℝ) (hN : N ≠ 0) (hh : h' ≠ 0) :
    2 * Real.pi * m * (2 * U / (3 * N)) / h' ^ 2 = 4 * Real.pi * m * U / (3 * N * h' ^ 2) := by
  field_simp <;> ring
theorem mercury_balance : |((-1.1517 + 7.952 + 16.114 - 0.013) * 8.314 : ℝ) - 190.4| < 0.1 ∧
    |(59100 / 629.9 : ℝ) - 93.8| < 0.1 ∧ |((75.9 + 27.5 * 0.748 + 59100 / 629.9) : ℝ) - 190.4| < 0.2 := by
  refine ⟨?_, ?_, ?_⟩ <;> (rw [abs_lt]; constructor <;> norm_num)
theorem degenerate_electrons : (1 / (8.5e28 * (4.3e-9) ^ 3) : ℝ) < 1.5e-4 := by norm_num

theorem nitrogen : |((-1.1517 + 1.5 * 3.3327 + 2.5 * 5.6976) * 8.314 : ℝ) - 150.4| < 0.1 ∧ |((3.9468 + 1) * 8.314 : ℝ) - 41.1| < 0.1 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

end

end WikiPhysics.SackurTetrodeEquation
