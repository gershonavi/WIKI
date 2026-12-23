import WikiPhysics.Basic

/-!
# Adaptive feedback cancellation — loop algebra, NLMS step size, acoustic delays

* Experimental axiom: the molar gas constant from Moldover et al. (1988, acoustic resonator
  in argon), R = 8.314471 ± 0.000014 J mol⁻¹ K⁻¹.
* Within: the exact SI value since 2019, R = N_A k_B = 8.314462618… J mol⁻¹ K⁻¹, lies inside.
* Propagated bar: the speed of sound in dry air at 20 °C, c² = γRT/M with γ = 1.4,
  M = 0.0289647 kg/mol, satisfies 343.2² ≤ c² ≤ 343.3² for every R in the bar. This is used for
  the acoustic delay of a leakage path; it is propagation, not a test of the feedback theory.
* Theory (algebra, no data): the closed-loop response of a device with forward gain G,
  feedback path F and canceller estimate Fh is G/(1 − G(F − Fh)); with Fh = F it equals G.
  A residual path |F − Fh| = 0.1|F| raises the maximum stable gain tenfold (20 dB).
  One NLMS step on a single tap multiplies the error by (1 − μ); it shrinks iff 0 < μ < 2.
-/

namespace WikiPhysics.AdaptiveFeedbackCancellation

def moldoverR : Bar := ⟨8.314471 - 0.000014, 8.314471 + 0.000014⟩

axiom gasConstant : ℝ
axiom moldover_measured : moldoverR.mem gasConstant

/-- Exact SI value of R = N_A k_B (2019). -/
def R_SI : ℝ := 6.02214076e23 * 1.380649e-23

theorem si_within_error_bar : moldoverR.mem R_SI := by
  unfold R_SI
  show (8.314471 - 0.000014 : ℝ) ≤ 6.02214076e23 * 1.380649e-23 ∧
    (6.02214076e23 * 1.380649e-23 : ℝ) ≤ 8.314471 + 0.000014
  constructor <;> norm_num

theorem sound_speed_air (R : ℝ) (hR : moldoverR.mem R) :
    (343.2 : ℝ) ^ 2 ≤ 1.4 * R * 293.15 / 0.0289647 ∧
    1.4 * R * 293.15 / 0.0289647 ≤ (343.3 : ℝ) ^ 2 := by
  obtain ⟨h1, h2⟩ := hR
  have h1' : (8.314471 - 0.000014 : ℝ) ≤ R := h1
  have h2' : R ≤ (8.314471 + 0.000014 : ℝ) := h2
  constructor
  · rw [le_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_le_iff₀ (by norm_num)]; nlinarith

theorem measured_sound_speed :
    (343.2 : ℝ) ^ 2 ≤ 1.4 * gasConstant * 293.15 / 0.0289647 ∧
    1.4 * gasConstant * 293.15 / 0.0289647 ≤ (343.3 : ℝ) ^ 2 :=
  sound_speed_air _ moldover_measured

/-- Delay of a 2 cm leakage path at 343.2 m/s, in microseconds, is about 58.3. -/
theorem leak_delay : (58.2 : ℝ) ≤ 0.02 / 343.2 * 1e6 ∧ (0.02 / 343.2 * 1e6 : ℝ) ≤ 58.3 := by
  constructor <;> norm_num

/-- Closed loop: y = G(x + F y − Fh y) gives y = G x / (1 − G(F − Fh)). -/
theorem closed_loop (G F Fh x y : ℝ) (hden : 1 - G * (F - Fh) ≠ 0)
    (hy : y = G * (x + F * y - Fh * y)) : y = G * x / (1 - G * (F - Fh)) := by
  rw [eq_div_iff hden]
  linarith [hy]

/-- Perfect cancellation removes the loop entirely. -/
theorem perfect_cancellation (G F x : ℝ) : G * x / (1 - G * (F - F)) = G * x := by
  simp

/-- Loop gain with a 10 % residual path stays below one for any forward gain below 10/|F|. -/
theorem added_stable_gain (G F r : ℝ) (hF : 0 < F) (hG : 0 ≤ G) (hGF : G * F < 10)
    (hr : |r| = 0.1 * F) : G * |r| < 1 := by
  rw [hr]; nlinarith

theorem twenty_dB : (20 : ℝ) * Real.logb 10 10 = 20 := by
  rw [Real.logb_self_eq_one (by norm_num)]; norm_num

/-- Single-tap NLMS: the error contracts iff 0 < μ < 2. -/
theorem nlms_contracts (μ : ℝ) : |1 - μ| < 1 ↔ 0 < μ ∧ μ < 2 := by
  rw [abs_lt]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

end WikiPhysics.AdaptiveFeedbackCancellation
