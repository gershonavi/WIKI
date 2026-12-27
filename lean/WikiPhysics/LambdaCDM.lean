import WikiPhysics.Basic

/-!
# Lambda-CDM model — מודל ΛCDM

Checks of the derivations and worked numbers in the article.

* `dust_continuity`, `radiation_continuity`: with `ρ̇ = dρ/da · ȧ`, the scalings `ρ ∝ a⁻³` (w = 0)
  and `ρ ∝ a⁻⁴` (w = 1/3) satisfy the continuity equation `ρ̇ + 3(ȧ/a)(1+w)ρ = 0`
  (algebraic identity; the derivative of `aⁿ` is written in by hand).
* `critical_density`: `3H₀²/(8πG)` with H₀ = 67.4 km/s/Mpc is 8.52–8.55·10⁻²⁷ kg/m³.
* `omega_m`: `Ω_m h² = 0.1428` with h = 0.674 gives Ω_m between 0.3143 and 0.3144;
  `omega_b`, `omega_c`: 0.0493 and 0.264.
* `matter_lambda_equality`: with Ω_m = 0.3153, Ω_Λ = 0.6847 the equality scale factor
  `a³ = Ω_m/Ω_Λ` satisfies 0.772 < a < 0.773 (z ≈ 0.295); `acceleration_onset`:
  `a³ = Ω_m/(2Ω_Λ)` gives 0.612 < a < 0.613 (z ≈ 0.63).
* `deceleration_today`: `q₀ = Ω_m/2 − Ω_Λ` is −0.5271 (negative: accelerating).
* `z_equality`: `Ω_m h²/Ω_r h²` = 0.1428 / 4.18·10⁻⁵ is between 3416 and 3417.
* The age integral (13.79 Gyr from the arsinh formula) is **not checked** here.
* **Experimental axioms** (Planck 2018, as quoted by the English article):
  `omega_m_h2 ∈ [0.1417, 0.1439]` (0.1428 ± 0.0011, published 1σ).
  `components_within_error_bar`: Ω_b h² + Ω_c h² + Σm_ν/93.14 eV with Σm_ν = 0.06 eV
  (= 0.14304) lies inside that bar — the gap between 0.1424 and 0.1428 is the neutrinos.
* **Hubble tension**: `h0_planck ∈ [66.9, 67.9]` (67.4 ± 0.5, published) and
  `h0_local ∈ [72.0, 74.08]` (SH0ES 2022, 73.04 ± 1.04; value from memory, published 1σ).
  `hubble_tension_exclusion`: the two 1σ intervals do not overlap, and the central values differ
  by more than 4.8 combined standard deviations (`tension_sigma`).
-/

namespace WikiPhysics.LambdaCDM

noncomputable section

theorem dust_continuity (ρ0 a adot : ℝ) (ha : a ≠ 0) :
    (-3 * ρ0 * a ^ (-4 : ℤ) * adot) + 3 * (adot / a) * (ρ0 * a ^ (-3 : ℤ)) = 0 := by
  have : a ^ (-4 : ℤ) = a ^ (-3 : ℤ) / a := by
    rw [show (-4 : ℤ) = -3 - 1 by norm_num, zpow_sub₀ ha, zpow_one]
  rw [this]; field_simp; ring

theorem radiation_continuity (ρ0 a adot : ℝ) (ha : a ≠ 0) :
    (-4 * ρ0 * a ^ (-5 : ℤ) * adot) + 3 * (adot / a) * (1 + 1 / 3) * (ρ0 * a ^ (-4 : ℤ)) = 0 := by
  have : a ^ (-5 : ℤ) = a ^ (-4 : ℤ) / a := by
    rw [show (-5 : ℤ) = -4 - 1 by norm_num, zpow_sub₀ ha, zpow_one]
  rw [this]; field_simp; ring

def H0 : ℝ := 67.4 / 3.0857e19
def G : ℝ := 6.674e-11

theorem critical_density :
    (8.52e-27 : ℝ) < 3 * H0 ^ 2 / (8 * Real.pi * G) ∧ 3 * H0 ^ 2 / (8 * Real.pi * G) < 8.55e-27 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  unfold H0 G
  have hp : 0 < 8 * Real.pi * (6.674e-11 : ℝ) := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem omega_m : (0.3143 : ℝ) < 0.1428 / 0.674 ^ 2 ∧ 0.1428 / (0.674 : ℝ) ^ 2 < 0.3144 := by
  constructor <;> norm_num

theorem omega_b : (0.0493 : ℝ) < 0.0224 / 0.674 ^ 2 ∧ 0.0224 / (0.674 : ℝ) ^ 2 < 0.0494 := by
  constructor <;> norm_num

theorem omega_c : (0.264 : ℝ) < 0.120 / 0.674 ^ 2 ∧ 0.120 / (0.674 : ℝ) ^ 2 < 0.265 := by
  constructor <;> norm_num

def Om : ℝ := 0.3153
def OL : ℝ := 0.6847

theorem matter_lambda_equality : (0.772 : ℝ) ^ 3 < Om / OL ∧ Om / OL < (0.773 : ℝ) ^ 3 := by
  unfold Om OL; constructor <;> norm_num

theorem acceleration_onset : (0.612 : ℝ) ^ 3 < Om / (2 * OL) ∧ Om / (2 * OL) < (0.613 : ℝ) ^ 3 := by
  unfold Om OL; constructor <;> norm_num

theorem deceleration_today : Om / 2 - OL = -0.52705 := by unfold Om OL; norm_num

theorem z_equality : (3416 : ℝ) < 0.1428 / 4.18e-5 ∧ 0.1428 / (4.18e-5 : ℝ) < 3417 := by
  constructor <;> norm_num

/-- Planck 2018 total matter density Ω_m h² = 0.1428 ± 0.0011 (published 1σ). -/
axiom omega_m_h2 : ℝ
axiom omega_m_h2_bar : (0.1417 : ℝ) ≤ omega_m_h2 ∧ omega_m_h2 ≤ 0.1439

theorem components_within_error_bar :
    (0.1417 : ℝ) ≤ 0.0224 + 0.120 + 0.06 / 93.14 ∧ 0.0224 + 0.120 + 0.06 / (93.14 : ℝ) ≤ 0.1439 := by
  constructor <;> norm_num

theorem components_close : |0.0224 + 0.120 + 0.06 / (93.14 : ℝ) - omega_m_h2| ≤ 0.0014 := by
  have h := omega_m_h2_bar
  have e1 : (0.14304 : ℝ) < 0.0224 + 0.120 + 0.06 / 93.14 := by norm_num
  have e2 : 0.0224 + 0.120 + 0.06 / (93.14 : ℝ) < 0.14305 := by norm_num
  rw [abs_le]; constructor <;> linarith [h.1, h.2]

/-- Planck 2018 H₀ (km/s/Mpc), 67.4 ± 0.5 (published 1σ). -/
axiom h0_planck : ℝ
axiom h0_planck_bar : (66.9 : ℝ) ≤ h0_planck ∧ h0_planck ≤ 67.9
/-- SH0ES (2022) local H₀, 73.04 ± 1.04 (value from memory, published 1σ). -/
axiom h0_local : ℝ
axiom h0_local_bar : (72.0 : ℝ) ≤ h0_local ∧ h0_local ≤ 74.08

theorem hubble_tension_exclusion : h0_planck < h0_local := by
  have a := h0_planck_bar
  have b := h0_local_bar
  linarith [a.2, b.1]

theorem tension_sigma : (73.04 - 67.4 : ℝ) ^ 2 > 4.8 ^ 2 * (0.5 ^ 2 + 1.04 ^ 2) := by norm_num

end

end WikiPhysics.LambdaCDM
