import WikiPhysics.Basic

/-!
# Single-phase generator — worked numbers

* peak EMF of a rotating coil, ε₀ = N B A ω (N = 100, B = 0.5 T, A = 0.02 m², 50 Hz) ≈ 314 V,
  RMS ≈ 222 V;
* synchronous speed n = 120 f / P (50 Hz, 16⅔ Hz, 16.7 Hz, Ames 133 Hz);
* Ames (1891): 100 hp at 3000 V → about 25 A;
* single-phase power pulsates as P(1 + cos 2ωt), while three balanced phases give a constant sum
  (cos²x + cos²(x − 2π/3) + cos²(x + 2π/3) = 3/2);
* air-gap field of a revolving-field rotor, B = μ₀ N I / (2g), and μ₀ itself (CODATA 2022).
-/

namespace WikiPhysics.SinglePhaseGenerator

open Real

/-- Peak EMF N·B·A·2πf with N = 100, B = 0.5 T, A = 0.02 m², f = 50 Hz: ε₀ = 100π ∈ (314, 315) V. -/
theorem peak_emf : (314 : ℝ) < 100 * 0.5 * 0.02 * (2 * π * 50) ∧
    100 * 0.5 * 0.02 * (2 * π * 50) < (315 : ℝ) := by
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  constructor <;> nlinarith

/-- RMS value ε₀/√2 for ε₀ = 314.16 V, with √2 ∈ (1.4142, 1.4143): ∈ (222.1, 222.2) V. -/
theorem rms_emf (s : ℝ) (h1 : 1.4142 < s) (h2 : s < 1.4143) :
    (222.1 : ℝ) < 314.16 / s ∧ 314.16 / s < (222.2 : ℝ) := by
  have hs : 0 < s := by linarith
  constructor
  · rw [lt_div_iff₀ hs]; nlinarith
  · rw [div_lt_iff₀ hs]; nlinarith

/-- Synchronous speed in rpm, n = 120 f / P. -/
noncomputable def nsync (f P : ℝ) : ℝ := 120 * f / P

theorem speed_50Hz_2pole : nsync 50 2 = 3000 := by unfold nsync; norm_num
theorem speed_50Hz_4pole : nsync 50 4 = 1500 := by unfold nsync; norm_num
/-- The historical German railway frequency 50/3 Hz: a 2-pole machine turns at exactly 1000 rpm,
one third of a 2-pole 50 Hz machine. -/
theorem speed_16_2_3 : nsync (50 / 3) 2 = 1000 := by unfold nsync; norm_num
/-- Since 1995 the nominal value is 16.7 Hz: 1002 rpm. -/
theorem speed_16_7 : nsync 16.7 2 = 1002 := by unfold nsync; norm_num
/-- Ames (1891): 133 Hz from a 16-pole machine needs 997.5 rpm. -/
theorem speed_ames : nsync 133 16 = 997.5 := by unfold nsync; norm_num

/-- Ames: 100 hp = 74 570 W at 3000 V gives a current in (24.8, 24.9) A. -/
theorem ames_current : (24.8 : ℝ) < 100 * 745.7 / 3000 ∧ (100 : ℝ) * 745.7 / 3000 < 24.9 := by
  constructor <;> norm_num

/-- Single-phase instantaneous power: 2cos²x = 1 + cos 2x (pulsation at twice the frequency). -/
theorem single_phase_pulsation (x : ℝ) : 2 * cos x ^ 2 = 1 + cos (2 * x) := by
  rw [Real.cos_sq x]; ring

/-- Three balanced phases: the total instantaneous power is constant. -/
theorem three_phase_constant (x : ℝ) :
    cos x ^ 2 + cos (x - 2 * π / 3) ^ 2 + cos (x + 2 * π / 3) ^ 2 = 3 / 2 := by
  have h1 : 2 * π / 3 = π - π / 3 := by ring
  have hc : cos (2 * π / 3) = -1 / 2 := by
    rw [h1, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  have hs : sin (2 * π / 3) = Real.sqrt 3 / 2 := by
    rw [h1, Real.sin_pi_sub, Real.sin_pi_div_three]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp := Real.sin_sq_add_cos_sq x
  rw [Real.cos_sub, Real.cos_add, hc, hs]
  linear_combination (sin x ^ 2 / 2) * h3 + (3 / 2) * hp

/-- Neckarwestheim I traction generator: 14.5 kV × 12 kA = 174 MVA. -/
theorem neckarwestheim_rating : (14.5e3 : ℝ) * 12e3 = 174e6 := by norm_num

/-- Walchensee: 52 MW from a 200 m head at 90 % efficiency needs Q = P/(ρ g H η) ∈ (29.4, 29.5) m³/s. -/
theorem walchensee_flow : (29.4 : ℝ) < 52e6 / (1000 * 9.81 * 200 * 0.9) ∧
    (52e6 : ℝ) / (1000 * 9.81 * 200 * 0.9) < 29.5 := by
  constructor <;> norm_num

/-! ## The magnetic constant -/

/-- μ₀ in units of 10⁻⁶ N/A². -/
axiom mu0 : ℝ
/-- CODATA 2022: μ₀ = 1.25663706127(20) × 10⁻⁶ N/A² (from α⁻¹ = 137.035999177(21)). -/
axiom mu0_measured : (pm 1.25663706127 0.00000000020).mem mu0

/-- The pre-2019 defined value 4π × 10⁻⁷ N/A² (= 0.4π in these units) lies inside the error bar. -/
theorem classical_mu0_within_error_bar : (pm 1.25663706127 0.00000000020).mem (0.4 * π) := by
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  constructor
  · change (1.25663706127 : ℝ) - 0.00000000020 ≤ _; linarith
  · change _ ≤ (1.25663706127 : ℝ) + 0.00000000020; linarith

/-- A value off by one part per million is excluded. -/
theorem ppm_shift_excluded : ¬ (pm 1.25663706127 0.00000000020).mem 1.25663832 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Air-gap field of a 2-pole rotor, B = μ₀ N I / (2g), with N I = 2000 A·turns and g = 2 mm,
using the measured μ₀: B ∈ (0.628, 0.629) T. -/
theorem gap_field : (0.628 : ℝ) < mu0 * 1e-6 * 2000 / (2 * 0.002) ∧
    mu0 * 1e-6 * 2000 / (2 * 0.002) < (0.629 : ℝ) := by
  obtain ⟨h1, h2⟩ := mu0_measured
  change (1.25663706127 : ℝ) - 0.00000000020 ≤ mu0 at h1
  change mu0 ≤ (1.25663706127 : ℝ) + 0.00000000020 at h2
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

end WikiPhysics.SinglePhaseGenerator
