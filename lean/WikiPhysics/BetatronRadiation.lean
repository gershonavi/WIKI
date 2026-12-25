import Mathlib

/-!
# Betatron radiation from a plasma ion channel

No experimental axiom: the file checks the model relations of the article
(ion-channel focusing force, betatron frequency, wiggler-strength parameter K)
and its worked numbers for n_e = 10^25 m⁻³, γ = 400, r_β = 1 μm.
-/

namespace WikiPhysics.BetatronRadiation

def qe : ℝ := 1.602176634e-19
def me : ℝ := 9.1093837015e-31
def eps0 : ℝ := 8.8541878128e-12
def cl : ℝ := 299792458

/-- Ion-channel force: `-(e² n / (2 ε0)) r = -(m ω_p² / 2) r` when `ω_p² = n e² / (ε0 m)`. -/
theorem channel_force (e n ε m r ωp2 : ℝ) (hε : ε ≠ 0) (hm : m ≠ 0)
    (hw : ωp2 = n * e ^ 2 / (ε * m)) :
    -(e ^ 2 * n / (2 * ε)) * r = -(m * ωp2 / 2) * r := by
  rw [hw]
  first | (field_simp; ring) | field_simp

/-- Plasma frequency at n = 10^25 m⁻³: ω_p ∈ (1.783, 1.785) × 10¹⁴ rad/s. -/
theorem omega_p : (1.783e14:ℝ) < Real.sqrt (1e25 * qe ^ 2 / (eps0 * me)) ∧
    Real.sqrt (1e25 * qe ^ 2 / (eps0 * me)) < 1.785e14 := by
  unfold qe eps0 me
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Betatron frequency `ω_β = ω_p / √(2γ)` with γ = 400: √800 ∈ (28.28, 28.29). -/
theorem sqrt800 : (28.28:ℝ) < Real.sqrt 800 ∧ Real.sqrt 800 < 28.29 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Squaring the relation: `ω_β² · 2γ = ω_p²`. -/
theorem betatron_sq (ωp γ : ℝ) (hγ : 0 < γ) :
    (ωp / Real.sqrt (2 * γ)) ^ 2 * (2 * γ) = ωp ^ 2 := by
  have h : 0 < 2 * γ := by linarith
  rw [div_pow, Real.sq_sqrt h.le]
  first | (field_simp; ring) | field_simp

/-- Strength parameter `K = γ k_β r_β` with k_β = 21039 m⁻¹: K ∈ (8.41, 8.42). -/
theorem K_value : (8.41:ℝ) < 400 * 21039 * (1 / 1000000) ∧ (400:ℝ) * 21039 * (1 / 1000000) < 8.42 := by
  constructor <;> norm_num

/-- Doppler-upshifted wavelength `λ = λ_β (1 + K²/2) / (2γ²)` decreases with γ. -/
theorem wavelength_decreasing (lb K γ₁ γ₂ : ℝ) (hl : 0 < lb) (h1 : 0 < γ₁) (h12 : γ₁ < γ₂) :
    lb * (1 + K ^ 2 / 2) / (2 * γ₂ ^ 2) < lb * (1 + K ^ 2 / 2) / (2 * γ₁ ^ 2) := by
  have hA : 0 < lb * (1 + K ^ 2 / 2) := by positivity
  apply div_lt_div_of_pos_left hA (by positivity)
  nlinarith

end WikiPhysics.BetatronRadiation
