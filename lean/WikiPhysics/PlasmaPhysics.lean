import WikiPhysics.Basic

/-!
# Plasma (פלזמה (פיזיקה))

* **Constants.** `e` (exact SI) and `m_e` (CODATA 2022 axiom, from `WikiPhysics.Basic`); the
  vacuum permittivity is an axiom with its CODATA 2022 bar,
  `ε₀ = 8.8541878188(14) × 10⁻¹² F/m`.
* **No experimental axiom about plasmas.** The article's plasma numbers are textbook
  illustrations (typical densities and temperatures), not measurements, so there is no
  `*_within_error_bar` theorem; the file checks the derivations and the arithmetic.
* **Derivations.**
  - `screened_first_deriv`, `screened_second_deriv`: `g(r) = exp(−r/λ)` satisfies
    `g' = −g/λ` and `g'' = g/λ²`, so `φ = q g(r)/(4πε₀ r)` solves the linearized
    Poisson–Boltzmann equation `(1/r) (rφ)'' = φ/λ²` (Debye shielding);
  - `saha_root`: `x = (−S + √(S² + 4S))/2` solves `x² + S x − S = 0`, i.e. `x²/(1−x) = S`.
* **Coefficients from the constants.** `debye_coeff`: `7433² < ε₀/e < 7435²`, so
  `λ_D = 7434 √(T_eV/n)` m; `plasma_freq_coeff`: `(2π · 8.97)² < e²/(ε₀ m_e) < (2π · 8.99)²`,
  so `f_p = 8.98 √n` Hz; `gyro_electron_5T`: `e · 5/m_e ∈ (8.79, 8.80) × 10¹¹ s⁻¹`;
  `larmor_electron`: for `T = 10 keV`, `B = 5 T`, `r_L² = m_e T/(e B²)` lies between
  `(4.7 × 10⁻⁵)²` and `(4.8 × 10⁻⁵)²` m².
* **Worked numbers.** Tokamak Debye length (`T = 10⁴ eV`, `n = 10²⁰`): `λ_D² ∈
  ((7.433 × 10⁻⁵)², (7.435 × 10⁻⁵)²)`; plasma parameter `(4π/3) · 10²⁰ · (7.434 × 10⁻⁵)³ ∈
  (1.71, 1.73) × 10⁸`; Saha example `S = 3.3866 ⇒ x ∈ (0.8074, 0.8076)`; tokamak beta
  `2μ₀ p/B² ∈ (0.0322, 0.0323)` with `μ₀ = 4π × 10⁻⁷` (the pre-2019 exact value, accurate to
  10⁻¹⁰ relative).
* **Not checked.** The Saha equation itself and its prefactor `2.41 × 10²¹`, the
  exponential `exp(−15.78)`, the other entries of the table of plasmas, and the Alfvén speed.
-/

namespace WikiPhysics.PlasmaPhysics
open WikiPhysics Real

noncomputable section

/-- Vacuum permittivity, F/m. -/
axiom eps0 : ℝ
/-- CODATA 2022: `8.8541878188(14) × 10⁻¹²`. -/
axiom eps0_bar : 8.8541878174e-12 ≤ eps0 ∧ eps0 ≤ 8.8541878202e-12

/-! ## Debye shielding -/

theorem screened_first_deriv (L r : ℝ) :
    HasDerivAt (fun r => exp (-r / L)) (-(exp (-r / L)) / L) r := by
  have h1 : HasDerivAt (fun r : ℝ => -r / L) (-1 / L) r := by
    simpa using (hasDerivAt_id r).neg.div_const L
  have h2 := h1.exp
  convert h2 using 1
  ring

theorem screened_second_deriv (L r : ℝ) :
    HasDerivAt (fun r => -(exp (-r / L)) / L) (exp (-r / L) / L ^ 2) r := by
  have h3 := ((screened_first_deriv L r).neg).div_const L
  convert h3 using 1
  ring

theorem debye_coeff : (7433 : ℝ) ^ 2 < eps0 / e ∧ eps0 / e < (7435 : ℝ) ^ 2 := by
  obtain ⟨h1, h2⟩ := eps0_bar
  have he : (0 : ℝ) < e := by unfold e; norm_num
  constructor
  · rw [lt_div_iff₀ he]; unfold e at *; nlinarith
  · rw [div_lt_iff₀ he]; unfold e at *; nlinarith

theorem tokamak_debye :
    (7.433e-5 : ℝ) ^ 2 < eps0 / e * (1e4 / 1e20) ∧ eps0 / e * (1e4 / 1e20) < (7.435e-5 : ℝ) ^ 2 := by
  obtain ⟨h1, h2⟩ := debye_coeff
  constructor <;> nlinarith

theorem plasma_parameter_tokamak :
    (1.71e8 : ℝ) < 4 / 3 * π * 1e20 * (7.434e-5) ^ 3 ∧ 4 / 3 * π * 1e20 * (7.434e-5) ^ 3 < 1.73e8 := by
  have h1 := pi_gt_d4; have h2 := pi_lt_d4
  constructor <;> nlinarith

/-! ## Plasma frequency -/

theorem K_bounds : (3182 : ℝ) < e ^ 2 / (eps0 * m_e) ∧ e ^ 2 / (eps0 * m_e) < 3183 := by
  obtain ⟨a1, a2⟩ := eps0_bar
  obtain ⟨b1, b2⟩ := m_e_bar
  have ha : (0 : ℝ) < eps0 := by linarith
  have hb : (0 : ℝ) < m_e := by linarith
  have hp : 0 < eps0 * m_e := mul_pos ha hb
  have pl : (8.8541878174e-12 : ℝ) * 9.1093837111e-31 ≤ eps0 * m_e :=
    mul_le_mul a1 b1 (by norm_num) (by linarith)
  have pu : eps0 * m_e ≤ (8.8541878202e-12 : ℝ) * 9.1093837167e-31 :=
    mul_le_mul a2 b2 (by linarith) (by norm_num)
  have he : e = 1.602176634e-19 := rfl
  constructor
  · rw [lt_div_iff₀ hp, he]; nlinarith
  · rw [div_lt_iff₀ hp, he]; nlinarith

theorem plasma_freq_coeff :
    (2 * π * 8.97) ^ 2 < e ^ 2 / (eps0 * m_e) ∧ e ^ 2 / (eps0 * m_e) < (2 * π * 8.99) ^ 2 := by
  obtain ⟨k1, k2⟩ := K_bounds
  have h1 := pi_gt_d4; have h2 := pi_lt_d4
  have u : 2 * π * 8.97 < (56.361 : ℝ) := by linarith
  have l : (56.48 : ℝ) < 2 * π * 8.99 := by linarith
  have u0 : (0 : ℝ) < 2 * π * 8.97 := by linarith
  constructor
  · nlinarith
  · nlinarith

theorem gyro_electron_5T : (8.79e11 : ℝ) < e * 5 / m_e ∧ e * 5 / m_e < 8.80e11 := by
  obtain ⟨b1, b2⟩ := m_e_bar
  have hb : (0 : ℝ) < m_e := by linarith
  have he : e = 1.602176634e-19 := rfl
  constructor
  · rw [lt_div_iff₀ hb, he]; nlinarith
  · rw [div_lt_iff₀ hb, he]; nlinarith

theorem larmor_electron :
    (4.7e-5 : ℝ) ^ 2 < m_e * 1e4 / (e * 25) ∧ m_e * 1e4 / (e * 25) < (4.8e-5 : ℝ) ^ 2 := by
  obtain ⟨b1, b2⟩ := m_e_bar
  have he : e = 1.602176634e-19 := rfl
  have hp : (0 : ℝ) < e * 25 := by rw [he]; norm_num
  constructor
  · rw [lt_div_iff₀ hp, he]; nlinarith
  · rw [div_lt_iff₀ hp, he]; nlinarith

/-! ## Saha equation: solving the quadratic -/

theorem saha_root (S : ℝ) (hS : 0 ≤ S) :
    ((-S + sqrt (S ^ 2 + 4 * S)) / 2) ^ 2 + S * ((-S + sqrt (S ^ 2 + 4 * S)) / 2) - S = 0 := by
  have h : sqrt (S ^ 2 + 4 * S) ^ 2 = S ^ 2 + 4 * S := sq_sqrt (by positivity)
  linear_combination (1 / 4 : ℝ) * h

theorem saha_example :
    (0.8074 : ℝ) < (-3.3866 + sqrt (3.3866 ^ 2 + 4 * 3.3866)) / 2 ∧
    (-3.3866 + sqrt (3.3866 ^ 2 + 4 * 3.3866)) / 2 < (0.8076 : ℝ) := by
  have hv : (3.3866 : ℝ) ^ 2 + 4 * 3.3866 = 25.01591956 := by norm_num
  rw [hv]
  have lo : (5.0015 : ℝ) < sqrt 25.01591956 := by
    rw [show (5.0015 : ℝ) = sqrt (5.0015 ^ 2) from (sqrt_sq (by norm_num)).symm]
    exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hi : sqrt 25.01591956 < (5.0017 : ℝ) := by
    rw [show (5.0017 : ℝ) = sqrt (5.0017 ^ 2) from (sqrt_sq (by norm_num)).symm]
    exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor <;> linarith

/-! ## Plasma beta -/

theorem tokamak_beta :
    (0.0322 : ℝ) < 2 * (4 * π * 1e-7) * (2 * 1e20 * 1e4 * e) / 25 ∧
    2 * (4 * π * 1e-7) * (2 * 1e20 * 1e4 * e) / 25 < 0.0323 := by
  have h1 := pi_gt_d4; have h2 := pi_lt_d4
  have he : e = 1.602176634e-19 := rfl
  rw [he]
  constructor <;> nlinarith

end

end WikiPhysics.PlasmaPhysics
