import WikiPhysics.Basic

/-!
# AdS black hole — Hawking temperature, Hawking–Page transition, sign of Λ

* Experimental axiom: Planck 2018 dark-energy density parameter Ω_Λ = 0.6847 ± 0.0073.
* Excluded: with Λ = 3 Ω_Λ H₀²/c² and any H₀ ≠ 0, every Ω_Λ in the bar gives Λ > 0, so an
  anti-de Sitter universe (Λ < 0) is excluded. AdS black holes are a theoretical laboratory
  (AdS/CFT), not a model of our cosmos; this theorem records that honestly.
* Theory (algebra, units G = ħ = c = k_B = 1, AdS radius L = 1):
  T(r₊) = (1 + 3r₊²)/(4πr₊) ≥ √3/(2π) for every r₊ > 0 (minimum at r₊ = 1/√3);
  T(1) = 1/π (the Hawking–Page temperature);
  the free energy F = r₊(1 − r₊²)/4 is negative exactly when r₊ > 1.
* Number: the Hawking temperature of one solar mass in asymptotically flat space,
  ħc³/(8πGMk_B), lies in [6.16, 6.18]·10⁻⁸ K (M = 1.98841·10³⁰ kg, G = 6.6743·10⁻¹¹).
-/

namespace WikiPhysics.AdSBlackHole

def planckOmegaL : Bar := ⟨0.6847 - 0.0073, 0.6847 + 0.0073⟩

axiom omegaLambda : ℝ
axiom omegaLambda_measured : planckOmegaL.mem omegaLambda

theorem lambda_positive (Ω H : ℝ) (hΩ : planckOmegaL.mem Ω) (hH : H ≠ 0) :
    0 < 3 * Ω * H ^ 2 := by
  obtain ⟨h1, _⟩ := hΩ
  have h1' : (0.6847 - 0.0073 : ℝ) ≤ Ω := h1
  have : 0 < H ^ 2 := by positivity
  have : 0 < Ω := by linarith
  positivity

theorem ads_universe_excluded (H : ℝ) (hH : H ≠ 0) : ¬ (3 * omegaLambda * H ^ 2 < 0) := by
  have := lambda_positive omegaLambda H omegaLambda_measured hH
  linarith

theorem temperature_minimum (x : ℝ) (hx : 0 < x) :
    Real.sqrt 3 / (2 * Real.pi) ≤ (1 + 3 * x ^ 2) / (4 * Real.pi * x) := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have key : 2 * Real.sqrt 3 * x ≤ 1 + 3 * x ^ 2 := by
    nlinarith [sq_nonneg (Real.sqrt 3 * x - 1)]
  have hp := Real.pi_pos
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem hawking_page_temperature : (1 + 3 * (1 : ℝ) ^ 2) / (4 * Real.pi * 1) = 1 / Real.pi := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

theorem free_energy_negative (r : ℝ) (hr : 0 < r) : r * (1 - r ^ 2) / 4 < 0 ↔ 1 < r := by
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    have : 0 ≤ 1 - r ^ 2 := by nlinarith
    have : 0 ≤ r * (1 - r ^ 2) := mul_nonneg hr.le this
    linarith
  · intro h
    have : 1 - r ^ 2 < 0 := by nlinarith
    have : r * (1 - r ^ 2) < 0 := mul_neg_of_pos_of_neg hr this
    linarith

theorem solar_hawking_temperature :
    (6.16e-8 : ℝ) * (8 * Real.pi * 6.6743e-11 * 1.98841e30 * 1.380649e-23) ≤
      1.054571817e-34 * 299792458 ^ 3 ∧
    (1.054571817e-34 : ℝ) * 299792458 ^ 3 ≤
      6.18e-8 * (8 * Real.pi * 6.6743e-11 * 1.98841e30 * 1.380649e-23) := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  constructor <;> nlinarith

end WikiPhysics.AdSBlackHole
