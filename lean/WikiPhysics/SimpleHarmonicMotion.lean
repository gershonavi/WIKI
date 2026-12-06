import WikiPhysics.Basic

/-!
# Simple harmonic motion — worked algebra and numbers

* amplitude–phase form: A cos(ωt − φ) = c₁ cos ωt + c₂ sin ωt when A cos φ = c₁, A sin φ = c₂;
* energy: ½kA² sin² + ½kA² cos² = ½kA²; speed v² = ω²(A² − x²);
* a constant force (gravity on a vertical spring) only shifts the equilibrium;
* numbers: mass–spring, pendulum, HCl as a harmonic oscillator, large-amplitude correction;
* the seconds pendulum at Paris (L = g/π²), compared with the 18th-century measurements.
-/

namespace WikiPhysics.SimpleHarmonicMotion

open Real

/-- Amplitude–phase form of the general solution. -/
theorem amplitude_phase (A φ ω t c1 c2 : ℝ) (h1 : A * cos φ = c1) (h2 : A * sin φ = c2) :
    A * cos (ω * t - φ) = c1 * cos (ω * t) + c2 * sin (ω * t) := by
  rw [cos_sub, ← h1, ← h2]; ring

/-- Energy is constant: K + U = ½kA². -/
theorem energy (k A θ : ℝ) : k * A ^ 2 / 2 * sin θ ^ 2 + k * A ^ 2 / 2 * cos θ ^ 2 = k * A ^ 2 / 2 := by
  have := sin_sq_add_cos_sq θ
  linear_combination (k * A ^ 2 / 2) * this

/-- Speed at displacement x = A cos θ: v = −Aω sin θ, so v² = ω²(A² − x²). -/
theorem speed (A ω θ : ℝ) : (-(A * ω * sin θ)) ^ 2 = ω ^ 2 * (A ^ 2 - (A * cos θ) ^ 2) := by
  have := sin_sq_add_cos_sq θ
  linear_combination (A ^ 2 * ω ^ 2) * this

/-- Vertical spring: with x = x₀ + y and k x₀ = m g, the net force m g − k x is −k y. -/
theorem vertical_spring (m g k x0 y : ℝ) (h : k * x0 = m * g) : m * g - k * (x0 + y) = -(k * y) := by
  linear_combination -h

/-- 0.5 kg on a 20 N/m spring: T² = 4π²·m/k = 4π²/40; with π ∈ (3.14159, 3.1416),
T ∈ (0.993, 0.994) s (checked on squares). -/
theorem spring_period (p : ℝ) (h1 : 3.14159 < p) (h2 : p < 3.1416) :
    (0.993 : ℝ) ^ 2 < 4 * p ^ 2 * (0.5 / 20) ∧ 4 * p ^ 2 * (0.5 / 20) < (0.994 : ℝ) ^ 2 := by
  constructor <;> nlinarith

/-- HCl as a harmonic oscillator: k = 516 N/m, μ = 1.62665e-27 kg: ω² = k/μ ∈ (5.632², 5.633²)·10²⁸. -/
theorem hcl_omega : (5.632e14 : ℝ) ^ 2 < 516 / 1.62665e-27 ∧ (516 : ℝ) / 1.62665e-27 < (5.633e14) ^ 2 := by
  constructor <;> norm_num

/-- Large amplitude: T ≈ T₀(1 + θ₀²/16); at 20° (0.34907 rad) the correction is 0.76 %. -/
theorem large_amplitude : (0.0076 : ℝ) < 0.34907 ^ 2 / 16 ∧ (0.34907 : ℝ) ^ 2 / 16 < 0.0077 := by
  constructor <;> norm_num

/-- Seconds pendulum (period 2 s): L = g/π². Normal gravity at the Paris Observatory
(48°50′ N, 67 m): g = 9.809468 m/s², so L ∈ (0.99390, 0.99392) m. -/
noncomputable def Lparis : ℝ := 9.809468 / π ^ 2
noncomputable def Lequator : ℝ := 9.780327 / π ^ 2

theorem Lparis_bounds : (0.99390 : ℝ) < Lparis ∧ Lparis < 0.99392 := by
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  have q1 : (3.141592 : ℝ) ^ 2 < π ^ 2 := by nlinarith
  have q2 : π ^ 2 < (3.141593 : ℝ) ^ 2 := by nlinarith
  have hp : 0 < π ^ 2 := by positivity
  unfold Lparis
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem Lequator_lt : Lequator < 0.9910 := by
  have p1 := pi_gt_d6
  have q1 : (3.141592 : ℝ) ^ 2 < π ^ 2 := by nlinarith
  have hp : 0 < π ^ 2 := by positivity
  unfold Lequator
  rw [div_lt_iff₀ hp]; nlinarith

/-- Borda & Cassini (1792–98): 440.5593 lignes = 0.9938263 m at the Paris Observatory; the bar
±0.0005 m expresses the sub-millimetre accuracy of the 18th-century determinations. -/
axiom LMeas : ℝ
axiom LMeas_measured : (pm 0.9938263 0.0005).mem LMeas

theorem shm_within_error_bar : (pm 0.9938263 0.0005).mem Lparis := by
  obtain ⟨h1, h2⟩ := Lparis_bounds
  constructor
  · change (0.9938263 : ℝ) - 0.0005 ≤ _; linarith
  · change _ ≤ (0.9938263 : ℝ) + 0.0005; linarith

/-- With equatorial gravity the pendulum would be ~3 mm shorter (Richer, Cayenne 1672): excluded. -/
theorem equator_excluded : ¬ (pm 0.9938263 0.0005).mem Lequator := by
  have := Lequator_lt
  rintro ⟨h1, h2⟩
  change (0.9938263 : ℝ) - 0.0005 ≤ _ at h1
  linarith

end WikiPhysics.SimpleHarmonicMotion
