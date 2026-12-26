import WikiPhysics.Basic

/-!
# Physical cosmology (קוסמולוגיה פיזיקלית)

Checks of the derivations and worked numbers in the article. Inputs: `H₀ = 67.4 km/s/Mpc`,
`Ω_m = 0.315`, `Ω_Λ = 0.685` (Planck 2018 central values, quoted from memory and used as
exact inputs), `1 Mpc = 3.0857e22 m`, `G = 6.674e-11`, `1 Gyr = 3.156e16 s`.

Exact derivations:
* `newtonian_friedmann`: a shell of radius `R` around a sphere of density `ρ` with energy
  `E = ½ m Ṙ² − G M m/R`, `M = (4π/3)ρR³`, satisfies `(Ṙ/R)² = (8πG/3)ρ + 2E/(mR²)`;
* `matter_solution`: for `a ∝ t^{2/3}` (so `H = 2/(3t)`) and `ρ = ρ₀ (t₀/t)²`, the Friedmann
  equation `H² = (8πG/3)ρ` holds for all `t` iff `ρ₀ = 1/(6πG t₀²)`;
* `deceleration`: `q₀ = Ω_m/2 − Ω_Λ = −0.5275 < 0` (accelerating);
* `accel_onset`: the expansion began to accelerate at `a³ = Ω_m/(2Ω_Λ)`, `a ∈ (0.612, 0.613)`,
  i.e. redshift `z ∈ (0.631, 0.634)`.

Numbers:
* `rho_crit_value`: `ρ_c = 3H₀²/(8πG) ∈ (8.53, 8.54)×10⁻²⁷ kg/m³`;
* `hubble_time`: `1/H₀ ∈ (14.50, 14.51)` Gyr; `eds_age`: `2/(3H₀) ∈ (9.67, 9.68)` Gyr;
* `wien_cmb`: `b/T₀ = 2.8978e-3/2.7255 ∈ (1.063, 1.064)` mm; `recomb_T`: `2.7255·1101 ∈ (3000, 3001)` K;
* `helium_fraction`: `n/p = 1/7` gives `Y = 2(n/p)/(1 + n/p) = 1/4`.

Experiment (two axioms):
* `age_obs`: the Planck 2018 ΛCDM age `13.787 ± 0.020` Gyr (published bar, quoted from memory).
  `eds_age_outside_error_bar`: a flat matter-only universe with the same `H₀` would be younger
  than 9.68 Gyr — excluded by more than 4 Gyr. (The ΛCDM age formula with `arsinh` is not
  checked here.)
* `Yp_obs`: the primordial helium mass fraction, `0.245 ± 0.003` (PDG review value, from memory).
  The bar used, `[0.239, 0.251]`, is **ours** (twice the quoted error).
  `helium_within_error_bar`: the simple estimate `1/4` lies inside it. The input `n/p = 1/7`
  is itself an estimate (freeze-out plus free neutron decay), not derived here.
-/

namespace WikiPhysics.PhysicalCosmology

noncomputable section

theorem newtonian_friedmann (G ρ R Rdot m E : ℝ) (hR : R ≠ 0) (hm : m ≠ 0)
    (hE : E = m * Rdot ^ 2 / 2 - G * ((4 / 3) * Real.pi * ρ * R ^ 3) * m / R) :
    (Rdot / R) ^ 2 = 8 * Real.pi * G / 3 * ρ + 2 * E / (m * R ^ 2) := by
  rw [hE]
  first | (field_simp; ring) | field_simp

theorem matter_solution (G ρ0 t0 t : ℝ) (hG : 0 < G) (ht0 : 0 < t0) (ht : 0 < t) :
    (2 / (3 * t)) ^ 2 = 8 * Real.pi * G / 3 * (ρ0 * (t0 / t) ^ 2) ↔
      ρ0 = 1 / (6 * Real.pi * G * t0 ^ 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : t ≠ 0 := ht.ne'
  have h2 : t0 ≠ 0 := ht0.ne'
  have h3 : Real.pi ≠ 0 := hpi.ne'
  have h4 : G ≠ 0 := hG.ne'
  have ht2 : 0 < t ^ 2 := pow_pos ht 2
  have hc : 4 / (9 * t ^ 2) ≠ 0 := (div_pos (by norm_num) (by linarith)).ne'
  have hne : 6 * Real.pi * G * t0 ^ 2 ≠ 0 := by positivity
  have key : 8 * Real.pi * G / 3 * (ρ0 * (t0 / t) ^ 2) - (2 / (3 * t)) ^ 2
      = 4 / (9 * t ^ 2) * (ρ0 * (6 * Real.pi * G * t0 ^ 2) - 1) := by
    first | (field_simp; ring) | field_simp
  constructor
  · intro h
    have h0 : 4 / (9 * t ^ 2) * (ρ0 * (6 * Real.pi * G * t0 ^ 2) - 1) = 0 := by
      rw [← key]; linarith
    rcases mul_eq_zero.mp h0 with h' | h'
    · exact absurd h' hc
    · rw [eq_div_iff hne]; linarith
  · intro h
    have h5 : ρ0 * (6 * Real.pi * G * t0 ^ 2) = 1 := by
      rw [h]; field_simp
    have h6 : 8 * Real.pi * G / 3 * (ρ0 * (t0 / t) ^ 2) - (2 / (3 * t)) ^ 2 = 0 := by
      rw [key, h5]; ring
    linarith

def Om : ℝ := 0.315
def OL : ℝ := 0.685

theorem deceleration : Om / 2 - OL = -0.5275 ∧ Om / 2 - OL < 0 := by
  unfold Om OL; norm_num

theorem accel_onset : (0.612 : ℝ) ^ 3 < Om / (2 * OL) ∧ Om / (2 * OL) < (0.613 : ℝ) ^ 3 ∧
    (0.631 : ℝ) < 1 / 0.613 - 1 ∧ (1 : ℝ) / 0.612 - 1 < 0.634 := by
  unfold Om OL; norm_num

/-- `H₀` in s⁻¹. -/
def H0 : ℝ := 67.4e3 / 3.0857e22
def Gn : ℝ := 6.674e-11

theorem rho_crit_value : (8.53e-27 : ℝ) < 3 * H0 ^ 2 / (8 * Real.pi * Gn) ∧
    3 * H0 ^ 2 / (8 * Real.pi * Gn) < 8.54e-27 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hpos : 0 < 8 * Real.pi * Gn := by unfold Gn; positivity
  unfold H0
  constructor
  · rw [lt_div_iff₀ hpos]; unfold Gn; nlinarith
  · rw [div_lt_iff₀ hpos]; unfold Gn; nlinarith

theorem hubble_time : (14.50 : ℝ) < 1 / H0 / 3.156e16 ∧ 1 / H0 / 3.156e16 < 14.51 := by
  unfold H0; norm_num

theorem eds_age : (9.67 : ℝ) < 2 / (3 * H0) / 3.156e16 ∧ 2 / (3 * H0) / 3.156e16 < 9.68 := by
  unfold H0; norm_num

theorem wien_cmb : (1.063e-3 : ℝ) < 2.8978e-3 / 2.7255 ∧ (2.8978e-3 : ℝ) / 2.7255 < 1.064e-3 := by
  norm_num

theorem recomb_T : (3000 : ℝ) < 2.7255 * 1101 ∧ (2.7255 : ℝ) * 1101 < 3001 := by norm_num

theorem helium_fraction : 2 * ((1 : ℝ) / 7) / (1 + 1 / 7) = 1 / 4 := by norm_num

/-- Planck 2018 age of the universe, Gyr. -/
axiom age_obs : ℝ
axiom age_obs_bar : (13.767 : ℝ) ≤ age_obs ∧ age_obs ≤ 13.807

theorem eds_age_outside_error_bar : 2 / (3 * H0) / 3.156e16 + 4 < age_obs := by
  have := eds_age; have := age_obs_bar; linarith

/-- Primordial helium mass fraction. -/
axiom Yp_obs : ℝ
axiom Yp_obs_bar : (0.239 : ℝ) ≤ Yp_obs ∧ Yp_obs ≤ 0.251

theorem helium_within_error_bar :
    (0.239 : ℝ) ≤ 2 * ((1 : ℝ) / 7) / (1 + 1 / 7) ∧ 2 * ((1 : ℝ) / 7) / (1 + 1 / 7) ≤ 0.251 := by
  norm_num

end

end WikiPhysics.PhysicalCosmology
