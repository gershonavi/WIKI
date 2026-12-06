import WikiPhysics.Basic

/-!
# Seismic metamaterials — worked algebra and numbers

* Rayleigh waves in a Poisson solid (ν = ¼): the cubic factorises and v_R/v_S = √(2 − 2/√3) ≈ 0.9194;
* Bragg estimate for the Grenoble borehole array (a = 1.73 m, V_R = 78 m/s);
* locally resonant "mass-in-mass" unit: the effective mass is negative in the gap
  ω₀ < ω < ω₀√(1 + m₁/m₀);
* transformation acoustics: cylindrical cloak parameters at r = 1.5 (R₁ = 1, R₂ = 2);
* the acoustic analogue of permittivity is 1/K: adiabatic (Laplace) vs isothermal (Newton)
  bulk modulus of air, compared with Wong (1986).
-/

namespace WikiPhysics.SeismicMetamaterial

/-- Rayleigh's cubic for ν = ¼ factorises: η³ − 8η² + (56/3)η − 32/3 = (η − 4)(η² − 4η + 8/3). -/
theorem rayleigh_factor (η : ℝ) :
    η ^ 3 - 8 * η ^ 2 + 56 / 3 * η - 32 / 3 = (η - 4) * (η ^ 2 - 4 * η + 8 / 3) := by ring

/-- η = 2 − 2/√3 is a root of the quadratic factor. -/
theorem rayleigh_root : (2 - 2 / Real.sqrt 3) ^ 2 - 4 * (2 - 2 / Real.sqrt 3) + 8 / 3 = 0 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  field_simp
  nlinarith [h3]

/-- (v_R/v_S)² = 2 − 2/√3 ∈ (0.919², 0.92²): v_R ≈ 0.9194 v_S. -/
theorem rayleigh_ratio : (0.919 : ℝ) ^ 2 < 2 - 2 / Real.sqrt 3 ∧ 2 - 2 / Real.sqrt 3 < (0.92 : ℝ) ^ 2 := by
  have h1 : (1.7320 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h2 : Real.sqrt 3 < (1.7321 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hp : 0 < Real.sqrt 3 := by linarith
  have a : 2 / Real.sqrt 3 < 1.1548 := by rw [div_lt_iff₀ hp]; nlinarith
  have b : (1.1546 : ℝ) < 2 / Real.sqrt 3 := by rw [lt_div_iff₀ hp]; nlinarith
  constructor <;> nlinarith

/-- Bragg estimates for the Grenoble array: V_R/(2a) along a side, √2 V_R/(2a) along a diagonal
(√2 ∈ (1.414, 1.415)), and λ = V_R/f at 50 Hz. -/
theorem grenoble : (22.5 : ℝ) < 78 / (2 * 1.73) ∧ (78 : ℝ) / (2 * 1.73) < 22.6 ∧
    (31.8 : ℝ) < 1.414 * (78 / (2 * 1.73)) ∧ 1.415 * (78 / (2 * (1.73 : ℝ))) < 31.91 ∧
    (78 : ℝ) / 50 = 1.56 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Locally resonant unit: m_eff(ω) = m₀ + m₁ω₀²/(ω₀² − ω²) is negative for
ω₀² < ω² < ω₀²(1 + m₁/m₀) (written with x = ω², w = ω₀²). -/
theorem negative_mass (m0 m1 w x : ℝ) (h0 : 0 < m0) (hw : w < x) (hgap : m0 * x < (m0 + m1) * w) :
    m0 + m1 * w / (w - x) < 0 := by
  have hpos : 0 < x - w := by linarith
  have : m1 * w / (w - x) = -(m1 * w / (x - w)) := by
    rw [show w - x = -(x - w) by ring, div_neg]
  rw [this]
  have : m0 < m1 * w / (x - w) := by rw [lt_div_iff₀ hpos]; nlinarith
  linarith

/-- Gap edge for m₁/m₀ = ½: ω/ω₀ = √1.5 ∈ (1.224, 1.225). -/
theorem gap_edge : (1.224 : ℝ) ^ 2 < 1.5 ∧ (1.5 : ℝ) < 1.225 ^ 2 := by constructor <;> norm_num

/-- Cylindrical cloak (R₁ = 1, R₂ = 2) at r = 1.5: ρ_r = r/(r − R₁) = 3, ρ_θ = (r − R₁)/r = 1/3,
1/K = (R₂/(R₂ − R₁))² (r − R₁)/r = 4/3. -/
theorem cloak_params : (1.5 : ℝ) / (1.5 - 1) = 3 ∧ ((1.5 : ℝ) - 1) / 1.5 = 1 / 3 ∧
    ((2 : ℝ) / (2 - 1)) ^ 2 * ((1.5 - 1) / 1.5) = 4 / 3 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Laplace: c² = γRT/M with γ = 7/5, R = 8.314462618, T = 273.15 K, M = 0.0289645 kg/mol:
c ∈ (331.31, 331.33) m/s (checked on squares). -/
theorem laplace_sq : (331.31 : ℝ) ^ 2 < 1.4 * 8.314462618 * 273.15 / 0.0289645 ∧
    (1.4 : ℝ) * 8.314462618 * 273.15 / 0.0289645 < 331.33 ^ 2 := by
  constructor <;> norm_num

noncomputable def cLaplace : ℝ := Real.sqrt (1.4 * 8.314462618 * 273.15 / 0.0289645)
noncomputable def cNewton : ℝ := Real.sqrt (8.314462618 * 273.15 / 0.0289645)

theorem cLaplace_bounds : (331.31 : ℝ) < cLaplace ∧ cLaplace < 331.33 := by
  unfold cLaplace
  constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr laplace_sq.1
  · exact (Real.sqrt_lt' (by norm_num)).mpr laplace_sq.2

theorem cNewton_lt : cNewton < 281 := by
  unfold cNewton; exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

/-- Wong (1986): speed of sound in dry standard air at 0 °C, 331.29 ± 0.04 m/s. -/
axiom c0 : ℝ
axiom c0_measured : (pm 331.29 0.04).mem c0

theorem adiabatic_within_error_bar : (pm 331.29 0.04).mem cLaplace := by
  obtain ⟨h1, h2⟩ := cLaplace_bounds
  constructor
  · change (331.29 : ℝ) - 0.04 ≤ _; linarith
  · change _ ≤ (331.29 : ℝ) + 0.04; linarith

/-- Newton's isothermal bulk modulus (K = p) gives ≈ 280 m/s: excluded. -/
theorem isothermal_excluded : ¬ (pm 331.29 0.04).mem cNewton := by
  have := cNewton_lt
  rintro ⟨h1, h2⟩
  change (331.29 : ℝ) - 0.04 ≤ _ at h1
  linarith

end WikiPhysics.SeismicMetamaterial
