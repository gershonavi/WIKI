import Mathlib

/-!
# Magnetohydrodynamics — מגנטו-הידרודינמיקה

μ₀ is taken as 4π·10⁻⁷ (its measured value agrees to better than 10⁻⁹, far beyond what is needed here).

* `magnetic_pressure_1T`: 1/(8π·10⁻⁷) lies between 3.978·10⁵ and 3.980·10⁵ Pa.
* `pinch`: 100 kA at 1 cm gives exactly 2 T.
* `seawater_time`: μ₀σL² for σ = 5 S/m, L = 1 m is between 6.2 and 6.3 microseconds.
* `core_reynolds`: between 1400 and 1500 for the values in the table.
* `alfven_corona`: v_A² is between (6.89·10⁵)² and (6.90·10⁵)².
* `alfven_wave_speed`: the elimination step, ρ·u_tt = (B/μ₀)·B·u_zz gives u_tt = B²/(μ₀ρ)·u_zz.
* `hartmann_solution`: u = (G/k)(1 − cosh(m y)/cosh(m a)) solves G + η u'' − k u = 0 with η m² = k (the second derivative
  is entered in closed form), and vanishes at y = ±a.
* `hartmann_mercury`: Ha² = 0.01²·10⁶/0.0015 between 258² and 259².
* `generator_max`: K(1 − K) ≤ 1/4; `generator_power`: 80 MW/m³.
* `flux_freezing_star`: (7·10⁸/10⁴)² = 4.9·10⁹.

No experimental axiom: conductivities and speeds are rounded order-of-magnitude values.
-/

namespace WikiPhysics.MagnetohydrodynamicsBasics

noncomputable section

def mu0 : ℝ := 4 * Real.pi * 1e-7

theorem magnetic_pressure_1T : (3.978e5 : ℝ) < 1 / (2 * mu0) ∧ 1 / (2 * mu0) < 3.980e5 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have p0 := Real.pi_pos
  unfold mu0
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

theorem pinch : mu0 * 1e5 / (2 * Real.pi * 0.01) = 2 := by
  have p0 : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold mu0
  rw [div_eq_iff (by positivity)]
  ring

theorem seawater_time : (6.2e-6 : ℝ) < mu0 * 5 * 1 ^ 2 ∧ mu0 * 5 * 1 ^ 2 < 6.3e-6 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  unfold mu0
  constructor <;> nlinarith

theorem core_reynolds : (1400 : ℝ) < mu0 * 1e6 * 5e-4 * 2.3e6 ∧ mu0 * 1e6 * 5e-4 * 2.3e6 < 1500 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  unfold mu0
  constructor <;> nlinarith

theorem alfven_corona :
    (6.89e5 : ℝ) ^ 2 < 1e-3 ^ 2 / (mu0 * 1.67262e-12) ∧ 1e-3 ^ 2 / (mu0 * 1.67262e-12) < (6.90e5 : ℝ) ^ 2 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have p0 := Real.pi_pos
  unfold mu0
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

theorem alfven_wave_speed (ρ B m utt uzz : ℝ) (hρ : ρ ≠ 0) (hm : m ≠ 0)
    (h : ρ * utt = B / m * (B * uzz)) : utt = B ^ 2 / (m * ρ) * uzz := by
  have h2 : ρ * utt = ρ * (B ^ 2 / (m * ρ) * uzz) := by
    rw [h]
    first | (field_simp; done) | (field_simp; ring)
  exact mul_left_cancel₀ hρ h2

/-- Hartmann profile; u'' = −(G/k)·m²·cosh(m y)/cosh(m a) -/
theorem hartmann_solution (G k η m y a : ℝ) (hk : k ≠ 0) (hm : η * m ^ 2 = k) :
    G + η * (-(G / k) * m ^ 2 * (Real.cosh (m * y) / Real.cosh (m * a)))
      - k * (G / k * (1 - Real.cosh (m * y) / Real.cosh (m * a))) = 0 := by
  have hG : k * (G / k) = G := mul_div_cancel₀ G hk
  have e : G + η * (-(G / k) * m ^ 2 * (Real.cosh (m * y) / Real.cosh (m * a)))
      - k * (G / k * (1 - Real.cosh (m * y) / Real.cosh (m * a)))
      = G - (η * m ^ 2) * (G / k) * (Real.cosh (m * y) / Real.cosh (m * a))
        - k * (G / k) * (1 - Real.cosh (m * y) / Real.cosh (m * a)) := by ring
  rw [e, hm, hG]; ring

theorem hartmann_wall (G k m a : ℝ) :
    G / k * (1 - Real.cosh (m * a) / Real.cosh (m * a)) = 0 := by
  rw [div_self (Real.cosh_pos _).ne', sub_self, mul_zero]

theorem hartmann_mercury :
    (258 : ℝ) ^ 2 < 0.01 ^ 2 * 1e6 / 0.0015 ∧ (0.01 : ℝ) ^ 2 * 1e6 / 0.0015 < 259 ^ 2 := by
  constructor <;> norm_num

theorem generator_max (K : ℝ) : K * (1 - K) ≤ 1 / 4 := by nlinarith [sq_nonneg (K - 1 / 2)]

theorem generator_power : (20 : ℝ) * 1000 ^ 2 * 4 ^ 2 * (1 / 2 * (1 - 1 / 2)) = 80e6 := by norm_num

theorem flux_freezing_star : ((7e8 : ℝ) / 1e4) ^ 2 = 4.9e9 := by norm_num

end

end WikiPhysics.MagnetohydrodynamicsBasics
