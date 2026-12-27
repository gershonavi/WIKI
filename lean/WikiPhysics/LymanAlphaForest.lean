import Mathlib

/-!
# Lyman-alpha forest — יער ליימן-אלפא

* `line_positions`: 121.567·4 and 121.567·3.5 nm.
* `doppler_b`: b = √(2kT/m) at 20 000 K lies between 18.1 and 18.2 km/s.
* `gp_exponent`: (1+z)⁶ divided by (1+z)^{3/2}, written for squares: x¹²/x³ = x⁹.
* `hubble_z3`: E(3)² = 20.845 and 67.4·E(3) between 307.6 and 307.8 km/s/Mpc.
* `gp_depth`: the Gunn–Peterson depth for fully neutral gas at z = 3 is between 1.63e5 and 1.66e5.
* `neutral_fraction`, `mean_depth`: ionization equilibrium gives x_HI ≈ 5.5e-6 and τ ≈ 0.91.
* `line_centre`: τ₀ for N = 10¹⁴ cm⁻², b = 18.2 km/s.

One experimental axiom: H(z = 2.33) = 239.2 ± 4.8 km/s/Mpc for r_d = 147.09 Mpc (DESI 2024 IV,
arXiv:2404.03001, published bar). `lcdm_H_within_error_bar` checks flat ΛCDM with H₀ = 67.4, Ω_m = 0.315;
`present_rate_excluded` shows that the present-day rate is excluded.
Γ, the recombination coefficient and the cosmological parameters are inputs, not results.
-/

namespace WikiPhysics.LymanAlphaForest

noncomputable section

open Real

theorem line_positions :
    (121.567 : ℝ) * 4 = 486.268 ∧ (425.4 : ℝ) < 121.567 * 3.5 ∧ (121.567 : ℝ) * 3.5 < 425.5 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem doppler_b :
    (18.1 : ℝ) < Real.sqrt (2 * 1.380649e-23 * 20000 / 1.6735e-27) / 1000 ∧
      Real.sqrt (2 * 1.380649e-23 * 20000 / 1.6735e-27) / 1000 < 18.2 := by
  have h1 : (18100 : ℝ) < Real.sqrt (2 * 1.380649e-23 * 20000 / 1.6735e-27) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt (2 * 1.380649e-23 * 20000 / 1.6735e-27) < 18200 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

theorem gp_exponent (x : ℝ) (h : x ≠ 0) : x ^ 12 / x ^ 3 = x ^ 9 := by
  rw [div_eq_iff (pow_ne_zero 3 h)]; ring

/-- E(z) for flat ΛCDM with Ω_m = 0.315 -/
def E (x : ℝ) : ℝ := Real.sqrt (0.315 * x ^ 3 + 0.685)

theorem E3 : (4.565 : ℝ) < E 4 ∧ E 4 < 4.566 := by
  unfold E
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem hubble_z3 : (307.6 : ℝ) < 67.4 * E 4 ∧ 67.4 * E 4 < 307.8 := by
  have h := E3
  constructor <;> nlinarith [h.1, h.2]

def K : ℝ := 0.02654 * 0.4164 * 1.21567e-5
def nH3 : ℝ := 1.910e-7 * 64

theorem gp_depth :
    (1.63e5 : ℝ) < K * nH3 / 9.973e-18 ∧ K * nH3 / 9.973e-18 < 1.66e5 := by
  unfold K nH3; constructor <;> norm_num

theorem neutral_fraction :
    (5.5e-6 : ℝ) < 4.2e-13 * (1.08 * nH3) / 1e-12 ∧
      4.2e-13 * (1.08 * nH3) / 1e-12 < (5.6e-6 : ℝ) := by
  unfold nH3; constructor <;> norm_num

theorem mean_depth :
    (0.90 : ℝ) < K * nH3 / 9.973e-18 * (4.2e-13 * (1.08 * nH3) / 1e-12) ∧
      K * nH3 / 9.973e-18 * (4.2e-13 * (1.08 * nH3) / 1e-12) < (0.92 : ℝ) := by
  unfold K nH3; constructor <;> norm_num

theorem line_centre :
    (4.15 : ℝ) < 0.5642 * K * 1e14 / 1.82e6 ∧ 0.5642 * K * 1e14 / 1.82e6 < (4.18 : ℝ) := by
  unfold K; constructor <;> norm_num

/-- measured expansion rate at z = 2.33 in km/s/Mpc -/
axiom Hdesi : ℝ
/-- DESI 2024 IV: 239.2 ± 4.8 -/
axiom Hdesi_bar : |Hdesi - 239.2| ≤ 4.8

theorem E233 : (3.509 : ℝ) < E 3.33 ∧ E 3.33 < 3.510 := by
  unfold E
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem lcdm_H_within_error_bar : |67.4 * E 3.33 - 239.2| ≤ 4.8 := by
  have h := E233
  rw [abs_le]; constructor <;> nlinarith [h.1, h.2]

theorem present_rate_excluded : Hdesi ≠ 67.4 := by
  intro h
  have := Hdesi_bar
  rw [h, abs_le] at this
  linarith [this.1]

end

end WikiPhysics.LymanAlphaForest
