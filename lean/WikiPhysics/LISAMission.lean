import WikiPhysics.Basic

/-!
# LISA

**Experimental axiom (published bar).** `pf`: residual differential acceleration noise of LISA Pathfinder above 2 mHz,
1.74 ± 0.05 (units 10⁻¹⁵ m s⁻²/√Hz; Armano et al., PRL 120, 061101, 2018).
* `pathfinder_meets_requirement`: every value in the bar is below the LISA requirement 3 (same units; the requirement
  is a design number quoted from memory) by more than a factor 1.6.

Orbit geometry (first order in e): `circle_condition` (e² + i² = 4e² gives i² = 3e²), `radius_constant`,
`eccentricity_in_design_range`: e = L/(2√3 a) for L = 2.5·10⁹ m lies in the range 0.00478–0.00490 of the published
ESA trajectory design; `inclination`: i = L/(2a) lies in (0.0083, 0.0084) rad.

Chirp: `chirp_solution` — F = f^(−8/3) falls linearly, which is stated through τ = (3/8) f/ḟ for ḟ = k f^(11/3) in the
algebraic form used in the article. Numbers: arm displacement, transfer frequency, acceleration to displacement, beam radius, shot
noise (through squares), laser-frequency noise, orbital period of ZTF J1539+5027, and the ratio 10^(11/3) (through cubes).

**Not checked:** the quadrupole formula, the noise model and the orbits drawn in the figure.
-/

namespace WikiPhysics.LISAMission

open Real

noncomputable section

axiom pf : ℝ
axiom pf_bar : (pm 1.74 0.05).mem pf

theorem pathfinder_meets_requirement : pf * 1.6 < 3 ∧ 0 < pf := by
  obtain ⟨a, b⟩ := pf_bar
  constructor <;> linarith

/-! ## Orbit -/

theorem circle_condition (e i : ℝ) (h : e ^ 2 + i ^ 2 = (2 * e) ^ 2) : i ^ 2 = 3 * e ^ 2 := by linarith

/-- With `i² = 3e²` the distance from the guiding centre is `2ae` at every phase. -/
theorem radius_constant (a e i θ : ℝ) (h : i ^ 2 = 3 * e ^ 2) :
    (-(a * e * Real.cos θ)) ^ 2 + (2 * a * e * Real.sin θ) ^ 2 + (a * i * Real.cos θ) ^ 2 = (2 * a * e) ^ 2 := by
  have s := Real.sin_sq_add_cos_sq θ
  have e1 : (a * i * Real.cos θ) ^ 2 = a ^ 2 * i ^ 2 * Real.cos θ ^ 2 := by ring
  rw [e1, h]
  linear_combination (4 * a ^ 2 * e ^ 2) * s

theorem eccentricity_in_design_range :
    0.00478 < 2.5e9 / (2 * Real.sqrt 3 * 1.495978707e11) ∧
    2.5e9 / (2 * Real.sqrt 3 * 1.495978707e11) < 0.00490 := by
  have s1 : 1.7320 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt 3 < 1.7321 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hp : (0 : ℝ) < 2 * Real.sqrt 3 * 1.495978707e11 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; linarith

theorem inclination :
    0.0083 < (2.5e9 : ℝ) / (2 * 1.495978707e11) ∧ (2.5e9 : ℝ) / (2 * 1.495978707e11) < 0.0084 := by
  constructor <;> norm_num

/-! ## Chirp -/

/-- `∫_f^∞ f'^(−11/3) df' = (3/8) f^(−8/3)`, and with `ḟ = k f^(11/3)` the time left is `(3/8) f/ḟ`:
here `p = f^(8/3)`, so that `ḟ = k f p`. -/
theorem chirp_solution (k f p : ℝ) (hk : k ≠ 0) (hf : f ≠ 0) (hp : p ≠ 0) :
    1 / k * (3 / 8 * (1 / p)) = 3 / 8 * (f / (k * f * p)) := by
  first | (field_simp; ring) | field_simp

theorem frequency_ratio : (4641 : ℝ) ^ 3 < 10 ^ 11 ∧ (10 : ℝ) ^ 11 < 4642 ^ 3 := by constructor <;> norm_num

theorem merger_times :
    43 < 3 / 8 * 1e-4 / 9.91e-12 / (86400 : ℝ) ∧ 3 / 8 * 1e-4 / 9.91e-12 / (86400 : ℝ) < 44 ∧
    2.2 < 3 / 8 * 1e-3 / (9.91e-12 * 4641.6) / (3600 : ℝ) ∧
    3 / 8 * 1e-3 / (9.91e-12 * 4641.6) / (3600 : ℝ) < 2.3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem ztf_frequency : 4.82e-3 < (2 : ℝ) / (6.91 * 60) ∧ (2 : ℝ) / (6.91 * 60) < 4.83e-3 := by
  constructor <;> norm_num

/-! ## Measurement numbers -/

theorem displacement : (1e-20 : ℝ) * 2.5e9 = 2.5e-11 ∧ (1e-20 : ℝ) * 4000 = 4e-17 := by constructor <;> norm_num

theorem transfer_frequency :
    0.0190 < 299792458 / (2 * π * 2.5e9) ∧ 299792458 / (2 * π * 2.5e9) < 0.0191 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp : (0 : ℝ) < 2 * π * 2.5e9 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; linarith

theorem light_time : 8.3 < (2.5e9 : ℝ) / 299792458 ∧ (2.5e9 : ℝ) / 299792458 < 8.4 := by constructor <;> norm_num

theorem acceleration_to_displacement :
    7.5e-11 < 3e-15 / (2 * π * 1e-3) ^ 2 ∧ 3e-15 / (2 * π * 1e-3) ^ 2 < 7.7e-11 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have a : (9.869 : ℝ) < π ^ 2 := by nlinarith
  have b : π ^ 2 < (9.8697 : ℝ) := by nlinarith
  have e : (2 * π * 1e-3) ^ 2 = 4e-6 * π ^ 2 := by ring
  rw [e]
  have hp : (0 : ℝ) < 4e-6 * π ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; linarith

theorem beam_radius : 8.8e3 < (1.064e-6 : ℝ) / 0.3 * 2.5e9 ∧ (1.064e-6 : ℝ) / 0.3 * 2.5e9 < 8.9e3 := by
  constructor <;> norm_num

/-- (hν/P) for 5e-10 W, and the displacement noise through its square. -/
theorem shot_noise :
    (3.2e-12 : ℝ) ^ 2 < (1.69e-7) ^ 2 * (1.87e-19 / 5e-10) ∧ (1.69e-7 : ℝ) ^ 2 * (1.87e-19 / 5e-10) < (3.3e-12) ^ 2 := by
  constructor <;> norm_num

theorem laser_noise : 2.6e-6 < (2.5e7 : ℝ) * 30 / 2.8e14 ∧ (2.5e7 : ℝ) * 30 / 2.8e14 < 2.7e-6 := by
  constructor <;> norm_num

theorem million_years : 0.054 < (1.74e-15 : ℝ) * 1e6 * 3.156e7 ∧ (1.74e-15 : ℝ) * 1e6 * 3.156e7 < 0.056 := by
  constructor <;> norm_num

end

end WikiPhysics.LISAMission
