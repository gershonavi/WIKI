import Mathlib

/-!
# Scattering amplitude — משרעת פיזור

* `partial_wave`: e^{2iδ} − 1 = 2i e^{iδ} sin δ.
* `unitarity_circle`: with a = sin δ cos δ + i sin² δ, Re² + (Im − 1/2)² = 1/4.
* `optical_partial_wave`: |a|² = Im a, the optical theorem for one partial wave.
* `hard_sphere`: the wave sin(kr + δ) vanishes at R when δ = −kR; σ = 4πR² is four times πR².
* `rutherford`: the Yukawa/Born amplitude at μ = 0 becomes C/(4E sin²(θ/2)).
* `np_cross_section_within_error_bar`: π(3a_t² + a_s²) agrees with the measured cross-section.
* `triplet_only_excluded`: 4πa_t² is excluded by the measurement.

Experimental axioms (published bars): a_t = 5.424 ± 0.004 fm,
a_s = −23.740 ± 0.020 fm, free-proton cross-section 20.491 ± 0.014 b. The scattering lengths are extracted
partly from the same cross-section, so this is a consistency check and not an independent prediction.
* `breit_wigner`: at cot δ = 2(E₀−E)/Γ the modulus squared sin²δ = 1/(1+cot²δ) is the Lorentzian. `black_disc`: with η = 0 elastic and absorbed parts are equal; `odd_sum`: Σ(2l+1) = (L+1)².
* `well_matching`: tan(KR)/K = R − a gives the formula for a. `deuteron_triplet`: κ = 0.2316 fm⁻¹ and r_t = 1.759 fm give a_t inside the published bar of 5.424 ± 0.004.
* `one_MeV`: partial cross-sections at 1 MeV; `houk`: the 1971 value 20.436 ± 0.023 b is a second axiom, and π(3a_t²+a_s²) is within 0.12 b of it.
* `gold`, `nickel_mirror`: worked numbers. All n–p values were checked against arXiv:0704.1024.
-/

namespace WikiPhysics.ScatteringAmplitude

noncomputable section

theorem partial_wave (d : ℂ) :
    Complex.exp (2 * Complex.I * d) - 1 = 2 * Complex.I * (Complex.exp (Complex.I * d) * Complex.sin d) := by
  have e : Complex.exp (Complex.I * d) = Complex.cos d + Complex.sin d * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
  have h1 : Complex.exp (2 * Complex.I * d) =
      Complex.exp (Complex.I * d) * Complex.exp (Complex.I * d) := by
    rw [← Complex.exp_add]; congr 1; ring
  have h := Complex.sin_sq_add_cos_sq d
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  rw [h1, e]
  linear_combination h - Complex.sin d ^ 2 * hI

theorem unitarity_circle (d : ℝ) :
    (Real.sin d * Real.cos d) ^ 2 + (Real.sin d ^ 2 - 1 / 2) ^ 2 = 1 / 4 := by
  have h := Real.sin_sq_add_cos_sq d
  have c : Real.cos d ^ 2 = 1 - Real.sin d ^ 2 := by linarith
  rw [mul_pow, c]; ring

theorem optical_partial_wave (d : ℝ) :
    (Real.sin d * Real.cos d) ^ 2 + (Real.sin d ^ 2) ^ 2 = Real.sin d ^ 2 := by
  have h := Real.sin_sq_add_cos_sq d
  have c : Real.cos d ^ 2 = 1 - Real.sin d ^ 2 := by linarith
  rw [mul_pow, c]; ring

theorem hard_sphere (k R : ℝ) : Real.sin (k * R + -(k * R)) = 0 ∧
    4 * Real.pi * R ^ 2 = 4 * (Real.pi * R ^ 2) := by
  constructor
  · rw [add_neg_cancel, Real.sin_zero]
  · ring

/-- 2mC/(ħ² q²) with q = 2k s and E = ħ²k²/(2m), where s = sin(θ/2) -/
theorem rutherford (m C h k s : ℝ) (hm : m ≠ 0) (hh : h ≠ 0) (hk : k ≠ 0) (hs : s ≠ 0) :
    2 * m * C / (h ^ 2 * (2 * k * s) ^ 2) = C / (4 * (h ^ 2 * k ^ 2 / (2 * m)) * s ^ 2) := by
  first | (field_simp; ring) | field_simp

axiom at3 : ℝ
/-- triplet scattering length, fm -/
axiom at3_bar : |at3 - 5.424| ≤ 0.004
axiom as1 : ℝ
/-- singlet scattering length, fm -/
axiom as1_bar : |as1 - (-23.740)| ≤ 0.020
axiom sig : ℝ
/-- measured cross-section at zero energy, barn -/
axiom sig_bar : |sig - 20.491| ≤ 0.014

/-- predicted cross-section in barn, 1 b = 100 fm² -/
def pred : ℝ := Real.pi * (3 * at3 ^ 2 + as1 ^ 2) / 100

theorem pred_bounds : (20.43 : ℝ) < pred ∧ pred < (20.53 : ℝ) := by
  have a := abs_le.mp at3_bar
  have b := abs_le.mp as1_bar
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have a1 : (5.42 : ℝ) ≤ at3 := by linarith [a.1]
  have a2 : at3 ≤ (5.428 : ℝ) := by linarith [a.2]
  have b1 : (-23.76 : ℝ) ≤ as1 := by linarith [b.1]
  have b2 : as1 ≤ (-23.72 : ℝ) := by linarith [b.2]
  have t1 : (29.376 : ℝ) < at3 ^ 2 := by nlinarith
  have t2 : at3 ^ 2 < (29.464 : ℝ) := by nlinarith
  have s1 : (562.638 : ℝ) < as1 ^ 2 := by nlinarith
  have s2 : as1 ^ 2 < (564.538 : ℝ) := by nlinarith
  have x1 : (650.76 : ℝ) < 3 * at3 ^ 2 + as1 ^ 2 := by linarith
  have x2 : 3 * at3 ^ 2 + as1 ^ 2 < (652.94 : ℝ) := by linarith
  unfold pred
  constructor
  · rw [lt_div_iff₀ (by norm_num)]
    calc (20.43 : ℝ) * 100 < 3.1415 * 650.76 := by norm_num
      _ ≤ Real.pi * (3 * at3 ^ 2 + as1 ^ 2) :=
        mul_le_mul h1.le x1.le (by norm_num) Real.pi_pos.le
  · rw [div_lt_iff₀ (by norm_num)]
    calc Real.pi * (3 * at3 ^ 2 + as1 ^ 2) ≤ 3.1416 * 652.94 :=
        mul_le_mul h2.le x2.le (by positivity) (by norm_num)
      _ < (20.53 : ℝ) * 100 := by norm_num

theorem np_cross_section_within_error_bar : |pred - sig| < 0.08 := by
  obtain ⟨p, q⟩ := pred_bounds
  have s := abs_le.mp sig_bar
  rw [abs_lt]
  constructor <;> linarith [s.1, s.2]

/-- if the force did not depend on spin the cross-section would be 4πa_t², below 4 barn -/
theorem triplet_only_excluded : 4 * Real.pi * at3 ^ 2 / 100 < sig - 16 := by
  have a := abs_le.mp at3_bar
  have s := (abs_le.mp sig_bar).1
  have h2 := Real.pi_lt_d4
  have a1 : (5.42 : ℝ) ≤ at3 := by linarith [a.1]
  have a2 : at3 ≤ (5.428 : ℝ) := by linarith [a.2]
  have t2 : at3 ^ 2 ≤ (29.464 : ℝ) := by nlinarith
  have m : Real.pi * at3 ^ 2 ≤ 3.1416 * 29.464 :=
    mul_le_mul h2.le t2 (by positivity) (by norm_num)
  have n : (3.1416 : ℝ) * 29.464 < 92.6 := by norm_num
  have e : 4 * Real.pi * at3 ^ 2 / 100 = Real.pi * at3 ^ 2 * (4 / 100) := by ring
  rw [e]
  linarith

theorem breit_wigner (x G : ℝ) (hG : 0 < G) : 1 / (1 + (2 * x / G) ^ 2) = (G / 2) ^ 2 / (x ^ 2 + (G / 2) ^ 2) := by
  have h : G ≠ 0 := hG.ne'
  rw [div_eq_div_iff (by positivity) (by positivity)]
  field_simp
  try ring

theorem black_disc : ‖(1 : ℂ) - 0‖ ^ 2 = 1 - (0 : ℝ) ^ 2 := by simp

theorem odd_sum (L : ℕ) : ∑ l ∈ Finset.range (L + 1), (2 * l + 1) = (L + 1) ^ 2 := by
  induction L with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

theorem well_matching (t K R a : ℝ) (hK : K ≠ 0) (hR : R ≠ 0) (h : t / K = R - a) : a = R * (1 - t / (K * R)) := by
  have e : R * (1 - t / (K * R)) = R - t / K := by field_simp
  rw [e, h]; ring

theorem kappa_value : |(2 * 469.459 * 2.224566 / 197.327 ^ 2 : ℝ) - 0.2316 ^ 2| < 0.0001 := by rw [abs_lt]; constructor <;> norm_num

theorem deuteron_triplet : |(1 / (0.2316 - 1.759 / 2 * 0.2316 ^ 2) : ℝ) - 5.424| ≤ 0.004 := by
  rw [abs_le]; constructor <;> norm_num

theorem one_MeV : |(4 * 3.14159 / (0.01206 + (-0.1844 + 0.0106) ^ 2) : ℝ) - 297| < 1 ∧
    |(4 * 3.14159 / (0.01206 + (0.0421 + 0.0166) ^ 2) : ℝ) - 811| < 1.5 ∧ |(3 / 4 * 297 + 1 / 4 * 811 : ℝ) - 426| < 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> (rw [abs_lt]; constructor <;> norm_num)

axiom sigH : ℝ
/-- Houk 1971, barn -/
axiom sigH_bar : |sigH - 20.436| ≤ 0.023

theorem houk : |pred - sigH| < 0.12 := by
  obtain ⟨p, q⟩ := pred_bounds
  have s := abs_le.mp sigH_bar
  rw [abs_lt]
  constructor <;> linarith [s.1, s.2]

theorem gold : (1.44 * 2 * 79 / (4 * 5) : ℝ) = 11.376 ∧ |((11.376 / (1 / 2)) ^ 2 : ℝ) - 518| < 1 := by
  constructor
  · norm_num
  · rw [abs_lt]; constructor <;> norm_num

/-- θ_c² per Å² for nickel; 0.099° is 1.728e-3 rad -/
theorem nickel_mirror : |(9.4e-6 / 3.14159 : ℝ) - (0.099 * 3.14159 / 180) ^ 2| < 1e-8 := by rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.ScatteringAmplitude
