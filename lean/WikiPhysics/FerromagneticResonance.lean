import WikiPhysics.Basic

/-!
# Ferromagnetic resonance — תהודה פרומגנטית

Checks of the derivations and worked numbers in the article.

* `precession_condition`: if the linearized Landau–Lifshitz equations give ω m_x = γ b m_y and
  ω m_y = γ a m_x with m_x ≠ 0, then ω² = γ² a b, where a = H + (N_x − N_z)M and b = H + (N_y − N_z)M.
* `kittel_sphere`, `kittel_film_inplane`, `kittel_film_normal`: with N = (1/3, 1/3, 1/3) the product is H²;
  with the film normal along y (N_y = 1) and the field in plane it is H(H + M); with the field along the
  normal (N_z = 1) it is (H − M)².
* `gyromagnetic_ratio`: γ = g e/(2m_e) for g = 2.0023 is between 1.7608·10¹¹ and 1.7609·10¹¹ rad/(s·T).
* `permalloy_inplane`: 28.0·√(0.1·1.1) is between 9.28 and 9.30 GHz.
* `perpendicular_field`: 10 GHz on a normally magnetized permalloy film needs μ₀H = 1 + 10/28 ≈ 1.357 T.
* `linewidths`: 2αf/(γ/2π) at 10 GHz is 5.71 mT for α = 0.008 and 0.0214 mT for α = 3·10⁻⁵;
  the quality factors 1/(2α) are 62.5 and about 16 700.
* `afmr`: 28·√(2·50·0.8) is between 250 and 251 GHz.

No experimental axiom: M_s, α, H_E and H_A are nominal or illustrative values; γ/2π = 28.0 GHz/T is
used as a rounded value (its exact form is checked in `gyromagnetic_ratio`).
-/

namespace WikiPhysics.FerromagneticResonance

noncomputable section

open Real

theorem precession_condition (ω γ a b mx my : ℝ) (hx : mx ≠ 0)
    (h1 : ω * mx = γ * b * my) (h2 : ω * my = γ * a * mx) : ω ^ 2 = γ ^ 2 * a * b := by
  have h3 : ω ^ 2 * mx = γ ^ 2 * a * b * mx := by
    have : ω ^ 2 * mx = ω * (ω * mx) := by ring
    rw [this, h1]
    have : ω * (γ * b * my) = γ * b * (ω * my) := by ring
    rw [this, h2]; ring
  exact mul_right_cancel₀ hx h3

def kittel (H M Nx Ny Nz : ℝ) : ℝ := (H + (Nx - Nz) * M) * (H + (Ny - Nz) * M)

theorem kittel_sphere (H M : ℝ) : kittel H M (1 / 3) (1 / 3) (1 / 3) = H ^ 2 := by
  unfold kittel; ring

theorem kittel_film_inplane (H M : ℝ) : kittel H M 0 1 0 = H * (H + M) := by
  unfold kittel; ring

theorem kittel_film_normal (H M : ℝ) : kittel H M 0 0 1 = (H - M) ^ 2 := by
  unfold kittel; ring

/-- Electron mass (CODATA 2018 digits), kg. -/
def m_e : ℝ := 9.1093837015e-31

theorem gyromagnetic_ratio :
    (1.7608e11 : ℝ) < 2.0023 * e / (2 * m_e) ∧ 2.0023 * e / (2 * m_e) < 1.7609e11 := by
  unfold e m_e; constructor <;> norm_num

theorem permalloy_inplane :
    (9.28 : ℝ) < 28.0 * Real.sqrt (0.1 * (0.1 + 1.0)) ∧ 28.0 * Real.sqrt (0.1 * (0.1 + 1.0)) < 9.30 := by
  have s1 : (0.3315 : ℝ) < Real.sqrt (0.1 * (0.1 + 1.0)) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt (0.1 * (0.1 + 1.0)) < 0.3321 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

theorem perpendicular_field : (1.357 : ℝ) < 1 + 10 / 28 ∧ (1 : ℝ) + 10 / 28 < 1.358 := by
  constructor <;> norm_num

theorem linewidths :
    (5.71 : ℝ) < 1000 * 2 * 0.008 * 10 / 28 ∧ 1000 * 2 * 0.008 * 10 / 28 < (5.72 : ℝ) ∧
      (0.0214 : ℝ) < 1000 * 2 * 3e-5 * 10 / 28 ∧ 1000 * 2 * 3e-5 * 10 / 28 < (0.0215 : ℝ) ∧
      1 / (2 * (0.008 : ℝ)) = 62.5 ∧ (16600 : ℝ) < 1 / (2 * 3e-5) ∧ 1 / (2 * (3e-5 : ℝ)) < 16700 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem afmr : (250 : ℝ) < 28 * Real.sqrt (2 * 50 * 0.8) ∧ 28 * Real.sqrt (2 * 50 * 0.8) < 251 := by
  have s1 : (8.93 : ℝ) < Real.sqrt (2 * 50 * 0.8) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt (2 * 50 * 0.8) < 8.96 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

end

end WikiPhysics.FerromagneticResonance
