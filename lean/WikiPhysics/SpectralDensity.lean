import Mathlib

/-!
# Spectral density — צפיפות ספקטרלית

* `parseval_four`: for four real samples the sum of |X_k|²/16 equals the mean of x² (X₁ and X₃ are conjugate);
  `hand_example`: 3, 1, -1, 1 gives powers 1, 1, 0, 1.
* `lorentz_half`: 2σ²τ/(1 + (2πfτ)²) is half its value at 0 when 2πfτ = 1; `corner`: 159 Hz for 1 ms.
* `filter_primitive`: arctan(bf)/b is an antiderivative of 1/(1 + (bf)²).
* `nyquist_formula`: S/(4RC) = kT/C exactly when S = 4kTR.
* `kilo_ohm`, `ktc_noise`: bounds on the squares of 4.07 nV/√Hz and 64.4 µV.
* `boltzmann_within_error_bar`: the exact constant lies inside the bar of Johnson's value;
  `no_noise_excluded`.
* `welch`, `aliasing`, `centroid_vs_median`, `wave_height`.

Experimental axiom: Johnson's 1928 value, 1.27e-23 J/K with an uncertainty of 0.17e-23. Both numbers are
quoted from memory.
Not proved: the Wiener–Khinchin theorem, the improper integral, the statistics of the periodogram.
* `rc_filter`: |1 + iωRC|² = 1 + (ωRC)². `shot_noise`: 2eI for 1 mA. `quantum_corner`: k_BT/h at 300 K is 6.25 THz. `ar1`: values of 1/(1 − 2a cos ω + a²) for a = 0.9.
* `line_height`, `vibration`, `delay`: worked numbers. `exponential_tail`: d/dP of the exponential tail is −(1/2s²) times itself.
-/

namespace WikiPhysics.SpectralDensity

noncomputable section

open Real

theorem parseval_four (a b c d : ℝ) :
    ((a + b + c + d) ^ 2 + 2 * ((a - c) ^ 2 + (d - b) ^ 2) + (a - b + c - d) ^ 2) / 16
      = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) / 4 := by ring

theorem hand_example : ((3 : ℝ) + 1 + (-1) + 1) ^ 2 / 16 = 1 ∧
    (((3 : ℝ) - (-1)) ^ 2 + (1 - 1) ^ 2) / 16 = 1 ∧ ((3 : ℝ) - 1 + (-1) - 1) ^ 2 / 16 = 0 ∧
    ((3 : ℝ) ^ 2 + 1 ^ 2 + (-1) ^ 2 + 1 ^ 2) / 4 = 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

def lorentz (s t f : ℝ) : ℝ := 2 * s ^ 2 * t / (1 + (2 * π * f * t) ^ 2)

theorem lorentz_half (s t f : ℝ) (h : 2 * π * f * t = 1) : lorentz s t f = lorentz s t 0 / 2 := by
  unfold lorentz; rw [h]; norm_num

theorem corner : (159 : ℝ) < 1 / (2 * π * 0.001) ∧ 1 / (2 * π * 0.001) < (160 : ℝ) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have p : 0 < 2 * π * 0.001 := by positivity
  constructor
  · rw [lt_div_iff₀ p]; linarith
  · rw [div_lt_iff₀ p]; linarith

theorem filter_primitive (b f : ℝ) (hb : b ≠ 0) :
    HasDerivAt (fun x => Real.arctan (b * x) / b) (1 / (1 + (b * f) ^ 2)) f := by
  have h1 : HasDerivAt (fun x : ℝ => b * x) b f := by
    simpa using (hasDerivAt_id f).const_mul b
  have h := (h1.arctan).div_const b
  convert h using 1
  rw [mul_div_assoc, div_self hb, mul_one]

theorem nyquist_formula (S k T R C : ℝ) (hR : R ≠ 0) (hC : C ≠ 0) :
    S / (4 * R * C) = k * T / C ↔ S = 4 * k * T * R := by
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hR) hC) hC]
  constructor
  · intro h
    have e : C * S = C * (4 * k * T * R) := by linarith
    exact mul_left_cancel₀ hC e
  · intro h; rw [h]; ring

def kB : ℝ := 1.380649e-23

theorem kilo_ohm : (4.07e-9 : ℝ) ^ 2 < 4 * kB * 300 * 1000 ∧
    4 * kB * 300 * 1000 < (4.08e-9 : ℝ) ^ 2 := by unfold kB; constructor <;> norm_num

theorem ktc_noise : (64e-6 : ℝ) ^ 2 < kB * 300 / 1e-12 ∧ kB * 300 / 1e-12 < (65e-6 : ℝ) ^ 2 := by
  unfold kB; constructor <;> norm_num

axiom kJohnson : ℝ
/-- Boltzmann constant from the noise of resistors, J/K -/
axiom kJohnson_bar : |kJohnson - 1.27e-23| ≤ 0.17e-23

theorem boltzmann_within_error_bar : |kB - 1.27e-23| ≤ 0.17e-23 := by
  unfold kB; rw [abs_le]; constructor <;> norm_num

theorem no_noise_excluded : kJohnson ≠ 0 := by
  intro h
  have b := abs_le.mp kJohnson_bar
  rw [h] at b
  have := b.1
  norm_num at this

theorem welch : 1 / Real.sqrt 64 = 0.125 := by
  have e : Real.sqrt 64 = 8 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  rw [e]; norm_num

/-- 900 Hz sampled at 1000 Hz gives the same samples as 100 Hz -/
theorem aliasing (n : ℕ) : Real.cos (2 * π * 900 * (n / 1000)) = Real.cos (2 * π * 100 * (n / 1000)) := by
  have e : 2 * π * 900 * ((n : ℝ) / 1000) = n * (2 * π) - 2 * π * 100 * (n / 1000) := by ring
  rw [e, Real.cos_nat_mul_two_pi_sub]

theorem centroid_vs_median : ((3 : ℝ) * 100 + 1 * 1000) / (3 + 1) = 325 ∧ (3 : ℝ) > (3 + 1) / 2 := by
  constructor <;> norm_num

theorem wave_height : 4 * (0.5 : ℝ) = 2 ∧ (0.5 : ℝ) ^ 2 = 0.25 := by constructor <;> norm_num

theorem rc_filter (x : ℝ) : Complex.normSq (1 + x * Complex.I) = 1 + x ^ 2 := by
  rw [Complex.normSq_apply]; simp; ring

theorem shot_noise : (1.78e-11 : ℝ) ^ 2 < 2 * 1.602176634e-19 * 1e-3 ∧ 2 * 1.602176634e-19 * 1e-3 < (1.8e-11 : ℝ) ^ 2 := by
  constructor <;> norm_num

theorem quantum_corner : |(1.380649e-23 * 300 / 6.62607015e-34 / 1e12 : ℝ) - 6.25| < 0.01 := by rw [abs_lt]; constructor <;> norm_num

theorem ar1 : (1 / (1 - 2 * 0.9 * 1 + 0.9 ^ 2) : ℝ) = 100 ∧ |(1 / (1 - 2 * 0.9 * (-1) + 0.9 ^ 2) : ℝ) - 0.28| < 0.01 := by
  constructor
  · norm_num
  · rw [abs_lt]; constructor <;> norm_num

theorem line_height : ((10 : ℝ) ^ 2 * 10 / 2) / 4 ^ 2 = 31.25 := by norm_num

theorem vibration : |((2 * 3.14159 * 10) ^ 4 * 1e-12 : ℝ) - 1.56e-5| < 0.01e-5 := by rw [abs_lt]; constructor <;> norm_num

theorem delay : (36 / 360 / 100 : ℝ) = 1e-3 := by norm_num

theorem exponential_tail (s P : ℝ) : HasDerivAt (fun p => Real.exp (-(1 / (2 * s ^ 2)) * p)) (-(1 / (2 * s ^ 2)) * Real.exp (-(1 / (2 * s ^ 2)) * P)) P := by
  have h1 : HasDerivAt (fun p : ℝ => -(1 / (2 * s ^ 2)) * p) (-(1 / (2 * s ^ 2))) P := by
    have h := (hasDerivAt_id' P).const_mul (-(1 / (2 * s ^ 2)))
    rwa [mul_one] at h
  convert h1.exp using 1
  ring

end

end WikiPhysics.SpectralDensity
