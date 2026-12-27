import WikiPhysics.Basic

/-!
# Quantum point contact — מגע נקודתי קוונטי

Checks of the derivations and worked numbers in the article.

* Saddle point: `tT ε = 1/(1 + e^(−2πε))` is 1/2 at the top (`tT_zero`), satisfies `T(ε) + T(−ε) = 1`
  (`tT_symm`), and equals 0.9 at `ε = ln 9/(2π)` (`tT_ninety`), so the 10–90 % width is `(2 ln 9/2π)ħω_x`,
  whose coefficient lies in (0.699, 0.700) (`step_width`).
* Semiclassical action (`tunnel_action`): with `½ m ω² x₀² = ε ħ ω`, `π m ω x₀²/ħ = 2π ε`.
* Magnetic field: `complete_square` is the identity behind the hybrid subbands; `hybrid_table` gives the
  occupations 6, 5, 3, 1 (as inequalities for `E_F/ħω + 1/2`).
* `thermal_width`: 2 ln 9 lies in (4.394, 4.396).
* `half_plateau`: the average of N and N + 1.
* `fano`: the noise factors 0, 1/10, 1/2 of the examples.
* Numbers: mean free path (8.3–8.5 µm), cyclotron energy (1.72–1.73 meV per tesla), Fermi energy
  (12.8–12.9 meV), detector current, noise and time.

**No experimental axiom.** The step values are compared in the module `ConductanceQuantum`; the accuracy of the
plateaus ("about one per cent") and the 0.7 feature are quoted qualitatively. The exact parabolic-barrier
transmission, the Landauer formula and the separability of the saddle are used, not derived here.
-/

namespace WikiPhysics.QuantumPointContact

open Real

noncomputable section

/-- Transmission of a parabolic barrier. -/
def tT (ε : ℝ) : ℝ := 1 / (1 + Real.exp (-(2 * π * ε)))

theorem tT_zero : tT 0 = 1 / 2 := by
  unfold tT
  rw [mul_zero, neg_zero, Real.exp_zero]; norm_num

theorem tT_symm (ε : ℝ) : tT ε + tT (-ε) = 1 := by
  unfold tT
  have e : -(2 * π * -ε) = 2 * π * ε := by ring
  rw [e, Real.exp_neg]
  have h : Real.exp (2 * π * ε) ≠ 0 := (Real.exp_pos _).ne'
  have h1 : 1 + Real.exp (2 * π * ε) ≠ 0 := by positivity
  have h2 : 1 + (Real.exp (2 * π * ε))⁻¹ ≠ 0 := by positivity
  have h3 : 1 / (1 + (Real.exp (2 * π * ε))⁻¹) = Real.exp (2 * π * ε) / (1 + Real.exp (2 * π * ε)) := by
    rw [div_eq_div_iff h2 h1, one_mul, mul_add, mul_one, mul_inv_cancel₀ h, add_comm]
  rw [h3, ← add_div, add_comm (Real.exp (2 * π * ε)) 1, div_self h1]

theorem tT_ninety : tT (Real.log 9 / (2 * π)) = 0.9 := by
  unfold tT
  have hp : (2 * π) ≠ 0 := by positivity
  have e : 2 * π * (Real.log 9 / (2 * π)) = Real.log 9 := by
    rw [← mul_div_assoc, mul_comm (2 * π) (Real.log 9), mul_div_assoc, div_self hp, mul_one]
  rw [e, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

/-- From `2^84 < 3^53` and `3^41 < 2^65`. -/
theorem log_nine : 2.1971 < Real.log 9 ∧ Real.log 9 < 2.1978 := by
  have a := Real.log_two_gt_d9
  have b := Real.log_two_lt_d9
  have e : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
  have lo : (84 : ℝ) * Real.log 2 < 53 * Real.log 3 := by
    have h : Real.log ((2 : ℝ) ^ 84) < Real.log ((3 : ℝ) ^ 53) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h
    exact_mod_cast h
  have up : (41 : ℝ) * Real.log 3 < 65 * Real.log 2 := by
    have h : Real.log ((3 : ℝ) ^ 41) < Real.log ((2 : ℝ) ^ 65) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h
    exact_mod_cast h
  rw [e]
  constructor <;> linarith

theorem step_width :
    0.699 < 2 * Real.log 9 / (2 * π) ∧ 2 * Real.log 9 / (2 * π) < 0.7 := by
  obtain ⟨a, b⟩ := log_nine
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp : (0 : ℝ) < 2 * π := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; linarith

theorem thermal_width : 4.394 < 2 * Real.log 9 ∧ 2 * Real.log 9 < 4.396 := by
  obtain ⟨a, b⟩ := log_nine
  constructor <;> linarith

theorem tunnel_action (m ω x0 ε hb : ℝ) (hω : ω ≠ 0) (hh : hb ≠ 0)
    (h : 1 / 2 * m * ω ^ 2 * x0 ^ 2 = ε * hb * ω) : π * m * ω * x0 ^ 2 / hb = 2 * π * ε := by
  have h2 : m * ω * x0 ^ 2 = 2 * ε * hb := by
    have : ω * (m * ω * x0 ^ 2) = ω * (2 * ε * hb) := by linear_combination 2 * h
    exact mul_left_cancel₀ hω this
  rw [div_eq_iff hh]; linear_combination π * h2

/-- Sum of the confinement and magnetic parabolas: one parabola of strength `a + b` plus a constant. -/
theorem complete_square (a b y yk : ℝ) (h : a + b ≠ 0) :
    b * (y - yk) ^ 2 + a * y ^ 2 = (a + b) * (y - b * yk / (a + b)) ^ 2 + a * b / (a + b) * yk ^ 2 := by
  have e1 : (a + b) * (y - b * yk / (a + b)) ^ 2
      = (a + b) * y ^ 2 - 2 * y * (b * yk) * ((a + b) / (a + b)) + (b * yk) ^ 2 / (a + b) * ((a + b) / (a + b)) := by
    ring
  rw [e1, div_self h]
  have e2 : (b * yk) ^ 2 / (a + b) + a * b / (a + b) * yk ^ 2 = b * yk ^ 2 * ((a + b) / (a + b)) := by ring
  rw [div_self h] at e2
  linear_combination -e2

/-- `N ≤ E/w + 1/2 < N + 1` for the squared hybrid energies `w² = 4 + (1.728 B)²`, `E = 12.86` meV. -/
theorem hybrid_table (w1 w2 w5 : ℝ) (h1 : 0 < w1) (h2 : 0 < w2) (h5 : 0 < w5)
    (e1 : w1 ^ 2 = 4 + 1.728 ^ 2) (e2 : w2 ^ 2 = 4 + (2 * 1.728) ^ 2) (e5 : w5 ^ 2 = 4 + (5 * 1.728) ^ 2) :
    (6 : ℝ) < 12.86 / 2 + 1 / 2 ∧ (12.86 : ℝ) / 2 + 1 / 2 < 7 ∧
    5 < 12.86 / w1 + 1 / 2 ∧ 12.86 / w1 + 1 / 2 < 6 ∧
    3 < 12.86 / w2 + 1 / 2 ∧ 12.86 / w2 + 1 / 2 < 4 ∧
    1 < 12.86 / w5 + 1 / 2 ∧ 12.86 / w5 + 1 / 2 < 2 := by
  have a1 : 2.6 < w1 := by nlinarith
  have b1 : w1 < 2.7 := by nlinarith
  have a2 : 3.9 < w2 := by nlinarith
  have b2 : w2 < 4.1 := by nlinarith
  have a5 : 8.8 < w5 := by nlinarith
  have b5 : w5 < 8.9 := by nlinarith
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : 4.5 < 12.86 / w1 := by rw [lt_div_iff₀ h1]; linarith
    linarith
  · have : 12.86 / w1 < 5.5 := by rw [div_lt_iff₀ h1]; linarith
    linarith
  · have : 2.5 < 12.86 / w2 := by rw [lt_div_iff₀ h2]; linarith
    linarith
  · have : 12.86 / w2 < 3.5 := by rw [div_lt_iff₀ h2]; linarith
    linarith
  · have : 0.5 < 12.86 / w5 := by rw [lt_div_iff₀ h5]; linarith
    linarith
  · have : 12.86 / w5 < 1.5 := by rw [div_lt_iff₀ h5]; linarith
    linarith

theorem half_plateau (N : ℝ) : (N + (N + 1)) / 2 = N + 1 / 2 := by ring

theorem fano :
    ((1 : ℝ) * (1 - 1) + 1 * (1 - 1)) / (1 + 1) = 0 ∧
    ((1 : ℝ) * (1 - 1) + 1 * (1 - 1) + 0.5 * (1 - 0.5)) / (1 + 1 + 0.5) = 1 / 10 ∧
    ((0.5 : ℝ) * (1 - 0.5)) / 0.5 = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- ħ = 1.054571817e-34 J s. -/
theorem mean_free_path :
    8.3e-6 < (1.054571817e-34 : ℝ) * 1.504e8 * 85 / 1.602176634e-19 ∧
    (1.054571817e-34 : ℝ) * 1.504e8 * 85 / 1.602176634e-19 < 8.5e-6 := by
  constructor <;> norm_num

theorem fermi_wavenumber :
    (1.503e8 : ℝ) ^ 2 < 2 * π * 3.6e15 ∧ 2 * π * 3.6e15 < (1.505e8 : ℝ) ^ 2 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor <;> nlinarith

theorem cyclotron_energy_meV :
    1.72 < (1.054571817e-34 : ℝ) / (0.067 * 9.1093837e-31) * 1000 ∧
    (1.054571817e-34 : ℝ) / (0.067 * 9.1093837e-31) * 1000 < 1.73 := by
  constructor <;> norm_num

theorem fermi_energy_meV :
    12.8 < (1.054571817e-34 * 1.504e8 : ℝ) ^ 2 / (2 * 0.067 * 9.1093837e-31) / 1.602176634e-22 ∧
    (1.054571817e-34 * 1.504e8 : ℝ) ^ 2 / (2 * 0.067 * 9.1093837e-31) / 1.602176634e-22 < 12.9 := by
  constructor <;> norm_num

theorem detector :
    (19.3e-9 : ℝ) < 1 / 2 * 7.748091729e-5 * 0.5e-3 ∧ 1 / 2 * 7.748091729e-5 * 0.5e-3 < (19.4e-9 : ℝ) ∧
    (1.0e-8 : ℝ) < 1.602176634e-19 * 1.937e-8 / (2 * (0.01 * 7.748091729e-5 * 0.5e-3) ^ 2) ∧
    1.602176634e-19 * 1.937e-8 / (2 * (0.01 * 7.748091729e-5 * 0.5e-3) ^ 2) < (1.1e-8 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

end

end WikiPhysics.QuantumPointContact
