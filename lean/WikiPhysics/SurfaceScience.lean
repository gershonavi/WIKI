import WikiPhysics.Basic

/-!
# Surface science — worked numbers

* Hertz–Knudsen flux Φ = p/√(2π m k_B T) for N₂ at 300 K: 2π m k_B T ≈ 1.2106 × 10⁻⁴⁵ (SI), so
  Φ/p ≈ 2.874 × 10²² m⁻²s⁻¹Pa⁻¹; at 10⁻⁶ torr, Φ ≈ 3.83 × 10¹⁸ m⁻²s⁻¹ and a Pt(111) monolayer
  (1.50 × 10¹⁹ m⁻²) is covered in ≈ 3.9 s; one langmuir ≈ 0.26 monolayer;
* Langmuir isotherm θ = Kp/(1+Kp) is ½ exactly at p = 1/K;
* Si(111)-7×7 period 7a/√2 with a = 5.431 Å ≈ 26.88 Å;
* LEED: λ = h/√(2 m_e e E) ≈ 1.0014 Å at 150 eV;
* STM: κ = √(2 m_e φ)/ħ ≈ 1.0868 Å⁻¹ for φ = 4.5 eV;
* Debye length in 0.1 M 1:1 electrolyte ≈ 0.961 nm;
* Sauerbrey sensitivity 2f₀²/√(ρ_q μ_q) ≈ 56.60 Hz cm²/μg for a 5 MHz crystal;
* potassium clusters (Andersson et al. 2011): bulk 3.7 ± 0.2 eV, surface 2.6 ± 0.2 eV; Ritchie's planar
  ω_p/√2 from any bulk value in the bar lands in the surface bar; the sphere value ω_p/√3 does not.
-/

namespace WikiPhysics.SurfaceScience

theorem hk_product : (1.2105e-45 : ℝ) < 2 * 3.14159 * (28.0134 * 1.66053906660e-27) * 1.380649e-23 * 300 ∧
    2 * (3.1416 : ℝ) * (28.0134 * 1.66053906660e-27) * 1.380649e-23 * 300 < 1.2107e-45 := by
  constructor <;> norm_num

theorem flux_per_pa (s : ℝ) (h1 : 3.4793e-23 < s) (h2 : s < 3.4795e-23) :
    (2.8739e22 : ℝ) < 1 / s ∧ 1 / s < 2.8742e22 := by
  have hs : 0 < s := by linarith
  constructor
  · rw [lt_div_iff₀ hs]; nlinarith
  · rw [div_lt_iff₀ hs]; nlinarith

theorem monolayer_time : (3.9 : ℝ) < 1.49967e19 / (2.87409e22 * 133.322368e-6) ∧
    (1.49967e19 : ℝ) / (2.87409e22 * 133.322368e-6) < 3.92 := by
  constructor <;> norm_num

theorem langmuir_dose : (0.255 : ℝ) < 2.87409e22 * 133.322368e-6 / 1.49967e19 ∧
    (2.87409e22 : ℝ) * 133.322368e-6 / 1.49967e19 < 0.256 := by
  constructor <;> norm_num

theorem langmuir_half (K : ℝ) (hK : 0 < K) : K * (1 / K) / (1 + K * (1 / K)) = 1 / 2 := by
  field_simp; ring

theorem si_7x7 (r : ℝ) (h1 : 1.41421 < r) (h2 : r < 1.41422) :
    (26.88 : ℝ) < 7 * 5.431 / r ∧ 7 * 5.431 / r < 26.89 := by
  have hr : 0 < r := by linarith
  constructor
  · rw [lt_div_iff₀ hr]; nlinarith
  · rw [div_lt_iff₀ hr]; nlinarith

theorem leed_150eV : (6.6169e-24 : ℝ) ^ 2 < 2 * 9.1093837139e-31 * 1.602176634e-19 * 150 ∧
    2 * (9.1093837139e-31 : ℝ) * 1.602176634e-19 * 150 < 6.6170e-24 ^ 2 ∧
    (1.0013e-10 : ℝ) < 6.62607015e-34 / 6.6170e-24 ∧ (6.62607015e-34 : ℝ) / 6.6169e-24 < 1.0014e-10 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem stm_kappa : (1.0867e10 : ℝ) ^ 2 < 2 * 9.1093837139e-31 * (4.5 * 1.602176634e-19) / 1.054571817e-34 ^ 2 ∧
    2 * (9.1093837139e-31 : ℝ) * (4.5 * 1.602176634e-19) / 1.054571817e-34 ^ 2 < 1.0869e10 ^ 2 := by
  constructor <;> norm_num

theorem debye_01M : (0.9613e-9 : ℝ) ^ 2 < 78.4 * 8.8541878188e-12 * 1.380649e-23 * 298.15 /
      (2 * 1.602176634e-19 ^ 2 * (0.1 * 1000 * 6.02214076e23)) ∧
    78.4 * (8.8541878188e-12 : ℝ) * 1.380649e-23 * 298.15 / (2 * 1.602176634e-19 ^ 2 * (0.1 * 1000 * 6.02214076e23))
      < 0.9615e-9 ^ 2 := by
  constructor <;> norm_num

theorem sauerbrey (s : ℝ) (h1 : 883383 < s) (h2 : s < 883384) :
    (5.6600e7 : ℝ) < 2 * (5e6) ^ 2 / s ∧ 2 * (5e6 : ℝ) ^ 2 / s < 5.6601e7 := by
  have hs : 0 < s := by linarith
  constructor
  · rw [lt_div_iff₀ hs]; nlinarith
  · rw [div_lt_iff₀ hs]; nlinarith

axiom Ebulk_K : ℝ
axiom Ebulk_K_measured : (pm 3.7 0.2).mem Ebulk_K
axiom Esurf_K : ℝ
axiom Esurf_K_measured : (pm 2.6 0.2).mem Esurf_K

/-- Any bulk value B in [3.5, 3.9] gives B/√2 inside the surface bar (√2 ∈ (1.41421, 1.41422)). -/
theorem ritchie_within_error_bar (B r : ℝ) (hB : (pm 3.7 0.2).mem B) (h1 : 1.41421 < r) (h2 : r < 1.41422) :
    (pm 2.6 0.2).mem (B / r) := by
  obtain ⟨b1, b2⟩ := hB
  change (3.7:ℝ) - 0.2 ≤ B at b1; change B ≤ (3.7:ℝ) + 0.2 at b2
  have hr : 0 < r := by linarith
  constructor
  · show (2.6:ℝ) - 0.2 ≤ B / r
    rw [le_div_iff₀ hr]; nlinarith
  · show B / r ≤ (2.6:ℝ) + 0.2
    rw [div_le_iff₀ hr]; nlinarith

/-- With √3 ∈ (1.73205, 1.73206), B/√3 ≤ 3.9/1.73205 < 2.26 < 2.4: excluded. -/
theorem sphere_excluded (B r : ℝ) (hB : (pm 3.7 0.2).mem B) (h1 : 1.73205 < r) (h2 : r < 1.73206) :
    ¬ (pm 2.6 0.2).mem (B / r) := by
  obtain ⟨_, b2⟩ := hB
  change B ≤ (3.7:ℝ) + 0.2 at b2
  rintro ⟨l, _⟩
  change (2.6:ℝ) - 0.2 ≤ B / r at l
  have hr : 0 < r := by linarith
  rw [le_div_iff₀ hr] at l
  nlinarith

end WikiPhysics.SurfaceScience
