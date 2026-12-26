import WikiPhysics.Basic

/-!
# Reflection coefficient — מקדם החזרה

Exact checks of the derivations in the article:
* `line_gamma`: at a load, `V = V⁺ + V⁻`, `I = (V⁺ − V⁻)/Z₀` and `V = Z_L I` give
  `V⁻/V⁺ = (Z_L − Z₀)/(Z_L + Z₀)`;
* `quarter_wave`: replacing Γ by −Γ in `Z₀(1 + Γ)/(1 − Γ)` turns `Z_L` into `Z₀²/Z_L`;
* `normal_incidence`: continuity `E_i + E_r = E_t`, `n₁(E_i − E_r) = n₂E_t` gives
  `E_r/E_i = (n₁ − n₂)/(n₁ + n₂)` and `E_t/E_i = 2n₁/(n₁ + n₂)`; `energy_balance`: `r² + (n₂/n₁)t² = 1`;
* `gamma_complex`: for `Z_L = 50 + 50j`, `Z₀ = 50`: `Γ = 0.2 + 0.4j` (checked as
  `Γ (Z_L + Z₀) = Z_L − Z₀` in ℂ);
* `vswr_75`: Γ = 0.2 gives VSWR = 1.5 and reflected power 4%; `vswr_golden`: |Γ| = 1/√5 gives
  VSWR `(1 + 1/√5)/(1 − 1/√5) = (3 + √5)/2 ∈ (2.618, 2.619)`;
* numbers: `glass_R` (n = 1.5: 4%), `two_surfaces` (2R/(1+R) = 1/13 ≈ 7.69%), `mgf2_coating`
  (quarter-wave MgF₂ on glass: R ∈ (0.0141, 0.0142)), `air_water_sound`
  (intensity transmission `4Z₁Z₂/(Z₁+Z₂)²` for 413 and 1.48·10⁶ rayl ∈ (0.00111, 0.00112)),
  `step_potential` (E = 2V₀: R = 17 − 12√2 ∈ (0.0294, 0.0295)).

**Experimental axiom (our bar).** The refractive index of BK7 glass at 587.6 nm,
`nBK7 ∈ [1.5167, 1.5169]` (our bar around the catalogue value 1.5168).
`bk7_reflectance`: the normal-incidence reflectance lies in (0.0421, 0.0422).
-/

namespace WikiPhysics.ReflectionCoefficient

theorem line_gamma (Vp Vm Z0 ZL : ℝ) (hZ : Z0 ≠ 0) (hs : ZL + Z0 ≠ 0) (hVp : Vp ≠ 0)
    (h : Vp + Vm = ZL * ((Vp - Vm) / Z0)) : Vm / Vp = (ZL - Z0) / (ZL + Z0) := by
  rw [div_eq_div_iff hVp hs]
  field_simp at h
  linarith

theorem quarter_wave (Z0 ZL : ℝ) (hZ0 : Z0 ≠ 0) (hL : ZL ≠ 0) (hs : ZL + Z0 ≠ 0) :
    Z0 * (1 + -((ZL - Z0) / (ZL + Z0))) / (1 - -((ZL - Z0) / (ZL + Z0))) = Z0 ^ 2 / ZL := by
  have h1 : 1 + -((ZL - Z0) / (ZL + Z0)) = 2 * Z0 / (ZL + Z0) := by
    first | (field_simp; ring) | field_simp
  have h2 : 1 - -((ZL - Z0) / (ZL + Z0)) = 2 * ZL / (ZL + Z0) := by
    first | (field_simp; ring) | field_simp
  rw [h1, h2]
  first | (field_simp; ring) | field_simp

theorem normal_incidence (n1 n2 Ei Er Et : ℝ) (hs : n1 + n2 ≠ 0) (hE : Ei ≠ 0)
    (h1 : Ei + Er = Et) (h2 : n1 * (Ei - Er) = n2 * Et) :
    Er / Ei = (n1 - n2) / (n1 + n2) ∧ Et / Ei = 2 * n1 / (n1 + n2) := by
  constructor
  · rw [div_eq_div_iff hE hs]
    rw [← h1] at h2
    linarith
  · rw [div_eq_div_iff hE hs]
    have : Er = Et - Ei := by linarith
    rw [this] at h2
    linarith

theorem energy_balance (n1 n2 : ℝ) (h1 : n1 ≠ 0) (hs : n1 + n2 ≠ 0) :
    ((n1 - n2) / (n1 + n2)) ^ 2 + n2 / n1 * (2 * n1 / (n1 + n2)) ^ 2 = 1 := by
  first | (field_simp; ring) | field_simp

theorem gamma_complex :
    ((0.2 : ℂ) + 0.4 * Complex.I) * ((50 + 50 * Complex.I) + 50) = (50 + 50 * Complex.I) - 50 := by
  linear_combination (20 : ℂ) * Complex.I_sq

theorem vswr_75 : ((75 : ℝ) - 50) / (75 + 50) = 0.2 ∧ (1 + (0.2 : ℝ)) / (1 - 0.2) = 1.5 ∧
    (0.2 : ℝ) ^ 2 = 0.04 := by norm_num

theorem vswr_golden : (2.618 : ℝ) < (1 + 1 / Real.sqrt 5) / (1 - 1 / Real.sqrt 5) ∧
    (1 + 1 / Real.sqrt 5) / (1 - 1 / Real.sqrt 5) < 2.619 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have l : (2.2360 : ℝ) < Real.sqrt 5 := by
    have h : (2.2360 : ℝ) = Real.sqrt (2.2360 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [h]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have u : Real.sqrt 5 < (2.23607 : ℝ) := by
    have h : (2.23607 : ℝ) = Real.sqrt (2.23607 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [h]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs : Real.sqrt 5 ≠ 0 := by positivity
  have e : (1 + 1 / Real.sqrt 5) / (1 - 1 / Real.sqrt 5) = (Real.sqrt 5 + 1) / (Real.sqrt 5 - 1) := by
    have hd : Real.sqrt 5 - 1 ≠ 0 := by linarith
    first | (field_simp; ring) | field_simp
  rw [e]
  have hd : 0 < Real.sqrt 5 - 1 := by linarith
  constructor
  · rw [lt_div_iff₀ hd]; nlinarith
  · rw [div_lt_iff₀ hd]; nlinarith

theorem glass_R : ((1 - 1.5 : ℝ) / (1 + 1.5)) ^ 2 = 0.04 := by norm_num

theorem two_surfaces : 2 * (0.04 : ℝ) / (1 + 0.04) = 1 / 13 := by norm_num

theorem mgf2_coating : (0.0141 : ℝ) < ((1.5 - 1.38 ^ 2) / (1.5 + 1.38 ^ 2)) ^ 2 ∧
    ((1.5 - 1.38 ^ 2) / (1.5 + 1.38 ^ 2) : ℝ) ^ 2 < 0.0142 := by norm_num

theorem air_water_sound : (0.00111 : ℝ) < 4 * 413 * 1.48e6 / (413 + 1.48e6) ^ 2 ∧
    (4 * 413 * 1.48e6 / (413 + 1.48e6) ^ 2 : ℝ) < 0.00112 := by norm_num

theorem step_potential :
    ((1 - 1 / Real.sqrt 2) / (1 + 1 / Real.sqrt 2)) ^ 2 = 17 - 12 * Real.sqrt 2 ∧
    (0.0294 : ℝ) < 17 - 12 * Real.sqrt 2 ∧ 17 - 12 * Real.sqrt 2 < (0.0295 : ℝ) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : 0 < Real.sqrt 2 := by positivity
  have l : (1.41421 : ℝ) < Real.sqrt 2 := by
    have h : (1.41421 : ℝ) = Real.sqrt (1.41421 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [h]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have u : Real.sqrt 2 < (1.414214 : ℝ) := by
    have h : (1.414214 : ℝ) = Real.sqrt (1.414214 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [h]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨?_, by nlinarith, by nlinarith⟩
  have hs0 : Real.sqrt 2 ≠ 0 := hs.ne'
  have e : (1 - 1 / Real.sqrt 2) / (1 + 1 / Real.sqrt 2) = (Real.sqrt 2 - 1) / (Real.sqrt 2 + 1) := by
    have hd : Real.sqrt 2 + 1 ≠ 0 := by positivity
    first | (field_simp; ring) | field_simp
  rw [e]
  have hd : Real.sqrt 2 + 1 ≠ 0 := by positivity
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hd)]
  linear_combination (12 * Real.sqrt 2 + 8) * h2

/-- Refractive index of BK7 at 587.6 nm. -/
axiom nBK7 : ℝ
/-- Our bar around the catalogue value 1.5168. -/
axiom nBK7_bar : (1.5167 : ℝ) ≤ nBK7 ∧ nBK7 ≤ 1.5169

theorem bk7_reflectance : (0.0421 : ℝ) < ((nBK7 - 1) / (nBK7 + 1)) ^ 2 ∧
    ((nBK7 - 1) / (nBK7 + 1)) ^ 2 < 0.0422 := by
  obtain ⟨a, b⟩ := nBK7_bar
  have hp : 0 < nBK7 + 1 := by linarith
  have r1 : (0.20525 : ℝ) < (nBK7 - 1) / (nBK7 + 1) := by
    rw [lt_div_iff₀ hp]; nlinarith
  have r2 : (nBK7 - 1) / (nBK7 + 1) < (0.20540 : ℝ) := by
    rw [div_lt_iff₀ hp]; nlinarith
  constructor <;> nlinarith

end WikiPhysics.ReflectionCoefficient
