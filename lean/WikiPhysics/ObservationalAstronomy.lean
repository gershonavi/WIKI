import WikiPhysics.Basic

/-!
# Observational astronomy (אסטרונומיה תצפיתית)

Exact statements:
* `snr`: `S t / √((S+B) t) = S/√(S+B) · √t`; `four_times`: four times the exposure doubles the ratio;
* `mag25`, `exposure`, `hubble`, `seeing`, `parallax`: worked numbers.

Experiment (axioms with published bars, Event Horizon Telescope, ApJL 875, L6, 2019):
* `ring`: diameter of the crescent of M87, 42 ± 3 µas; `rg`: angular gravitational radius GM/(D c²), 3.8 ± 0.4 µas.
* `ring_resolved`: the resolution λ/D of the array (< 26 µas) is finer than the ring;
* `rg_within_error_bar`: 6.2e9 solar masses (stellar motions) at 16.8 Mpc give 3.64 µas, inside the bar of `rg`;
  `shadow`: this makes a shadow of 38 µas.

The mass from stellar motions, the baseline 10700 km, the sky brightness and the photon rate are from memory.
Not checked: diffraction theory, the theory of seeing, the shadow formula `2√27 GM/c²`.
-/

namespace WikiPhysics.ObservationalAstronomy

noncomputable section

open Real

theorem snr (S B t : ℝ) (ht : 0 < t) (h : 0 < S + B) :
    S * t / √((S + B) * t) = S / √(S + B) * √t := by
  rw [Real.sqrt_mul h.le]
  have h1 : √t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have h2 : √(S + B) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  have h3 : √t * √t = t := Real.mul_self_sqrt ht.le
  field_simp
  linear_combination (-S) * h3

theorem four_times (t : ℝ) : √(4 * t) = 2 * √t := by
  rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem mag25 : (100 : ℝ) ^ 5 = 1e10 := by norm_num

/-- exposure for a ratio of 10: `t = 100 (S+B) / S²` -/
theorem exposure : (100 * (50 + 1250) / 50 ^ 2 : ℝ) = 52 ∧
    (9.6 : ℝ) < (50 + 12500) / (50 + 1250) ∧ ((50 + 12500) / (50 + 1250) : ℝ) < (9.7 : ℝ) := by norm_num

/-- 1 rad = 206265 arcsec -/
theorem hubble : (0.057 : ℝ) < 1.22 * 5.5e-7 / 2.4 * 206265 ∧
    (1.22 * 5.5e-7 / 2.4 * 206265 : ℝ) < (0.058 : ℝ) := by norm_num

theorem seeing : (0.75 : ℝ) < 5.5e-7 / 0.15 * 206265 ∧ (5.5e-7 / 0.15 * 206265 : ℝ) < (0.76 : ℝ) := by norm_num

theorem parallax : (1.30 : ℝ) < 1 / 0.768 ∧ (1 / 0.768 : ℝ) < (1.31 : ℝ) := by norm_num

/-! ## The ring of M87 -/

axiom ring : ℝ
axiom ring_bar : (pm 42 3).mem ring

/-- resolution in µas -/
def res : ℝ := 1.3e-3 / 1.07e7 * 206265e6

theorem ring_resolved : res < ring := by
  have h : (42 - 3 : ℝ) ≤ ring := ring_bar.1
  have h2 : res < 26 := by unfold res; norm_num
  linarith [show (26 : ℝ) < 42 - 3 by norm_num]

/-- GM/(D c²) in µas for 6.2e9 solar masses (1.477 km each) at 16.8 Mpc -/
def rg_stars : ℝ := 6.2e9 * 1.477 / (16.8 * 3.0857e19) * 206265e6

axiom rg : ℝ
axiom rg_bar : (pm 3.8 0.4).mem rg

theorem rg_within_error_bar : (pm 3.8 0.4).mem rg_stars := by
  unfold rg_stars
  constructor <;> norm_num [pm]

theorem sqrt27 : (5.19 : ℝ) < √27 ∧ √27 < (5.2 : ℝ) := by
  constructor
  · apply Real.lt_sqrt_of_sq_lt; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- the shadow, 2√27 GM/(D c²), lies between 37.5 and 38.1 µas -/
theorem shadow : (37.5 : ℝ) < 2 * √27 * rg_stars ∧ 2 * √27 * rg_stars < (38.1 : ℝ) := by
  obtain ⟨h1, h2⟩ := sqrt27
  have r1 : (3.64 : ℝ) < rg_stars := by unfold rg_stars; norm_num
  have r2 : rg_stars < (3.65 : ℝ) := by unfold rg_stars; norm_num
  constructor <;> nlinarith

end

end WikiPhysics.ObservationalAstronomy
