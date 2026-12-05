import WikiPhysics.Basic

/-!
# Electrospray ionization

Checks for the Hebrew article "יינון אלקטרוספריי":

* the Rayleigh limit `q_R = 8π √(ε₀ γ r³)` solves `q² = 64π² ε₀ γ r³`
  (electrostatic pressure equal to the Laplace pressure);
* a 1 µm water droplet holds at most about 1.25·10⁵ elementary charges;
* after a Coulomb fission losing 2% of the mass and 15% of the charge, `q²/r³` drops to
  `0.85²/0.98 ≈ 0.737` of the limit;
* charge-state deconvolution: two adjacent peaks give `n = (m₂ - m_H)/(m₂ - m₁)` and `M`;
* charged-residue model: for a drop of protein density, `z_R²` is proportional to `M`,
  so `z_R ∝ √M`.
-/

namespace WikiPhysics.Electrospray

open WikiPhysics

/-- `q_R = 8π √(ε₀ γ r³)` satisfies `q_R² = 64 π² ε₀ γ r³`. -/
theorem rayleigh_limit (ε₀ γ r : ℝ) (h : 0 ≤ ε₀ * γ * r ^ 3) :
    (8 * Real.pi * Real.sqrt (ε₀ * γ * r ^ 3)) ^ 2 = 64 * Real.pi ^ 2 * (ε₀ * γ * r ^ 3) := by
  rw [mul_pow, Real.sq_sqrt h]; ring

/-- Balance of pressures: the electrostatic pressure `q²/(32π² ε₀ r⁴)` equals the Laplace
pressure `2γ/r` exactly when `q² = 64 π² ε₀ γ r³`. -/
theorem pressure_balance (q ε₀ γ r : ℝ) (hε : ε₀ ≠ 0) (hr : r ≠ 0) :
    q ^ 2 / (32 * Real.pi ^ 2 * ε₀ * r ^ 4) = 2 * γ / r ↔ q ^ 2 = 64 * Real.pi ^ 2 * ε₀ * γ * r ^ 3 := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hπ)) hε) (pow_ne_zero 4 hr)) hr]
  constructor
  · intro h
    have h4 : q ^ 2 * r = 64 * Real.pi ^ 2 * ε₀ * γ * r ^ 3 * r := by linarith
    exact mul_right_cancel₀ hr h4
  · intro h; rw [h]; ring

/-- 1 µm water drop (`γ = 0.072`, `ε₀ = 8.854·10⁻¹²`, `e = 1.602·10⁻¹⁹`): the number of
charges `N` with `N² = 64π² ε₀ γ r³/e²` satisfies `1.2·10⁵ < N < 1.3·10⁵`, i.e.
`(1.2·10⁵)² < N² < (1.3·10⁵)²`. -/
theorem water_drop_charges :
    (1.2e5 : ℝ) ^ 2 < 64 * Real.pi ^ 2 * (8.854e-12 * 0.072 * (1e-6) ^ 3) / (1.602e-19) ^ 2 ∧
      64 * Real.pi ^ 2 * (8.854e-12 * 0.072 * (1e-6) ^ 3) / (1.602e-19) ^ 2 < (1.3e5 : ℝ) ^ 2 := by
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  have q1 : (3.14 : ℝ) ^ 2 < Real.pi ^ 2 := pow_lt_pow_left₀ p1 (by norm_num) (by norm_num)
  have q2 : Real.pi ^ 2 < (3.15 : ℝ) ^ 2 := pow_lt_pow_left₀ p2 Real.pi_pos.le (by norm_num)
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

/-- After fission: `(0.85 q)² / (0.98 r³)` relative to `q²/r³`. -/
theorem after_fission : (0.73 : ℝ) < 0.85 ^ 2 / 0.98 ∧ (0.85 : ℝ) ^ 2 / 0.98 < 0.74 := by
  constructor <;> norm_num

/-- Deconvolution: peaks `m₁ = (M + n m_H)/n` and `m₂ = (M + (n-1) m_H)/(n-1)` give
`n = (m₂ - m_H)/(m₂ - m₁)`. -/
theorem deconvolution (M mH n : ℝ) (hn : 1 < n) (hM : 0 < M - mH * 0) (hpos : 0 < M) :
    let m₁ := (M + n * mH) / n
    let m₂ := (M + (n - 1) * mH) / (n - 1)
    (m₂ - mH) / (m₂ - m₁) = n := by
  intro m₁ m₂
  have h1 : n - 1 ≠ 0 := by linarith
  have h0 : n ≠ 0 := by linarith
  have hd : m₂ - m₁ = M / (n * (n - 1)) := by
    simp only [m₁, m₂]; field_simp <;> ring
  have hn2 : m₂ - mH = M / (n - 1) := by
    simp only [m₂]; field_simp <;> ring
  rw [hd, hn2]
  have hM0 : M ≠ 0 := hpos.ne'
  field_simp <;> ring

/-- Charged residue: with `r³ = 3M/(4πρ)`, `z_R² = 64 π² ε₀ γ r³ / e² = 48 π ε₀ γ M/(ρ e²)`,
which is linear in `M`. -/
theorem charged_residue (ε₀ γ M ρ e' : ℝ) (hρ : ρ ≠ 0) (he : e' ≠ 0) :
    64 * Real.pi ^ 2 * ε₀ * γ * (3 * M / (4 * Real.pi * ρ)) / e' ^ 2 =
      48 * Real.pi * ε₀ * γ * M / (ρ * e' ^ 2) := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp <;> ring

end WikiPhysics.Electrospray
