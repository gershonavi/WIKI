import WikiPhysics.Basic

/-!
# Superlens — worked numbers

* Abbe limit λ/(2 NA): 179 nm (500 nm, NA 1.4), 263 nm (NA 0.95), 130 nm (365 nm, NA 1.4);
* evanescent decay of a 120 nm grating in PMMA (ε = 2.301) at 365 nm: κ = 2π√(1/120² − 2.301/365²)
  ≈ 0.04538 nm⁻¹, so over 75 nm the field falls by e^{−3.40};
* slab transfer τ(κ) = 4μe^{−κd}/((1+μ)² − (1−μ)²e^{−2κd}): μ = 1 gives e^{−κd}, μ = −1 gives e^{+κd};
  the image condition e^{−κa}e^{κd}e^{−κ(d−a)} = 1;
* Fang et al.: ε_r = (−2.4012 + 0.2488 i)/2.301, |1+ε_r|²/|1−ε_r|² ≈ 0.003244;
* pass band 365/120 = 3.04 < 4.756; Swiss rolls at 21.5 MHz: λ = 13.94 m; grating coupler;
* hyperlens effective medium: ε_∥ = 0.3836, ε_⊥ ≈ −19.83, k_z²/k₀² ≈ 0.867 at k_x = 5k₀;
* Lee et al. (NJP 2005): image period 126 ± 7 nm for a 120 nm grating. Superlens (period kept) inside
  the bar; diffraction-limited imaging in PMMA (shortest period λ/n = 240.6 nm) and a half-period
  artefact (60 nm) excluded.
-/

namespace WikiPhysics.Superlens

theorem abbe : (178.5 : ℝ) < 500 / 2.8 ∧ (500 : ℝ) / 2.8 < 178.6 ∧
    (263.1 : ℝ) < 500 / 1.9 ∧ (500 : ℝ) / 1.9 < 263.2 ∧
    (130.3 : ℝ) < 365 / 2.8 ∧ (365 : ℝ) / 2.8 < 130.4 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- s = √(1/120² − 2.301/365²) (nm⁻¹ divided by 2π) ∈ (0.0072230, 0.0072232). -/
theorem s_bounds : (0.0072230 : ℝ) < Real.sqrt (1 / 120 ^ 2 - 2.301 / 365 ^ 2) ∧
    Real.sqrt (1 / 120 ^ 2 - 2.301 / 365 ^ 2) < 0.0072232 := by
  constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

/-- κ·75 = 2π·75·s ∈ (3.40, 3.41). -/
theorem decay_75nm (s : ℝ) (h1 : 0.0072230 < s) (h2 : s < 0.0072232) :
    (3.40 : ℝ) < 2 * Real.pi * s * 75 ∧ 2 * Real.pi * s * 75 < 3.41 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  constructor <;> nlinarith

theorem transfer_mu_plus (x : ℝ) : 4 * 1 * x / ((1 + 1) ^ 2 - (1 - 1) ^ 2 * x ^ 2) = x := by ring

theorem transfer_mu_minus (x : ℝ) (hx : 0 < x) :
    4 * (-1) * x / ((1 + -1) ^ 2 - (1 - -1) ^ 2 * x ^ 2) = 1 / x := by
  field_simp; ring

theorem image_condition (κ a d : ℝ) :
    Real.exp (-κ * a) * Real.exp (κ * d) * Real.exp (-κ * (d - a)) = 1 := by
  rw [← Real.exp_add, ← Real.exp_add]
  have h : -κ * a + κ * d + -κ * (d - a) = 0 := by ring
  rw [h, Real.exp_zero]

theorem fang_permittivity : (-1.0436 : ℝ) < -2.4012 / 2.301 ∧ (-2.4012 : ℝ) / 2.301 < -1.0435 ∧
    (0.1081 : ℝ) < 0.2488 / 2.301 ∧ (0.2488 : ℝ) / 2.301 < 0.1082 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem fang_ratio_sq :
    (0.003243 : ℝ) < ((1 - 2.4012 / 2.301) ^ 2 + (0.2488 / 2.301) ^ 2) / ((1 + 2.4012 / 2.301) ^ 2 + (0.2488 / 2.301) ^ 2) ∧
    ((1 - 2.4012 / 2.301) ^ 2 + (0.2488 / 2.301) ^ 2) / ((1 + 2.4012 / 2.301) ^ 2 + (0.2488 / 2.301) ^ 2) < (0.003246 : ℝ) := by
  constructor <;> norm_num

theorem pass_band : (365 : ℝ) / 120 < 4.756 := by norm_num

theorem swiss_roll : (13.94 : ℝ) < 299792458 / 21.5e6 ∧ (299792458 : ℝ) / 21.5e6 < 13.95 := by
  constructor <;> norm_num

theorem coupler : (1 : ℝ) < 365 / 100 - 365 / 150 ∧ (365 : ℝ) / 100 - 365 / 150 < 1.5 ∧
    (0.608 : ℝ) < 365 / 100 - 365 / 120 ∧ (365 : ℝ) / 100 - 365 / 120 < 0.609 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem emt : (0.5 : ℝ) * (-2.4012) + 0.5 * 3.1684 = 0.3836 ∧
    (-19.84 : ℝ) < (-2.4012 * 3.1684) / (0.5 * 3.1684 + 0.5 * (-2.4012)) ∧
    (-2.4012 * 3.1684 : ℝ) / (0.5 * 3.1684 + 0.5 * (-2.4012)) < -19.82 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem hyperlens_kz (e : ℝ) (h1 : -19.84 < e) (h2 : e < -19.82) :
    (0.866 : ℝ) < 0.3836 * (1 - 25 / e) ∧ 0.3836 * (1 - 25 / e) < 0.868 := by
  have he : e < 0 := by linarith
  have a1 : 25 / e < -1.2600 := by rw [div_lt_iff_of_neg he]; nlinarith
  have a2 : -1.2614 < 25 / e := by rw [lt_div_iff_of_neg he]; nlinarith
  constructor <;> nlinarith

/-- Lee et al. 2005: image period 126 ± 7 nm. -/
axiom period_exp : ℝ
axiom period_measured : (pm 126 7).mem period_exp

theorem superlens_within_error_bar : (pm 126 7).mem 120 := by
  constructor <;> norm_num

theorem diffraction_limited_excluded : ¬ (pm 126 7).mem (365 / Real.sqrt 2.301) := by
  rintro ⟨_, h2⟩
  change 365 / Real.sqrt 2.301 ≤ (126:ℝ) + 7 at h2
  have hs : Real.sqrt 2.301 < 1.517 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hp : 0 < Real.sqrt 2.301 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_le_iff₀ hp] at h2
  nlinarith

theorem half_period_excluded : ¬ (pm 126 7).mem 60 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

end WikiPhysics.Superlens
