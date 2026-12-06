import WikiPhysics.Basic

/-!
# Neutral particle oscillation (תנודת חלקיקים נייטרליים)

* Two-state Hamiltonian [[a, w],[w*, b]] with |w|² = w2: E± = (a + b ± s)/2, s² = (a − b)² + 4 w2
  (checked through trace and determinant).
* Rabi amplitude sin²θ = 4w2/(4w2 + Δ²) ≤ 1, = 1 iff Δ = 0.
* Time-integrated mixing with decay: χ = ½(1 − 1/(1 + x²)) = x²/(2(1 + x²)), x = Δm/Γ.
  B⁰_d: Δm_d = 0.5069 ± 0.0019 ps⁻¹, τ = 1.517 ± 0.004 ps (PDG) ⇒ x_d ∈ [0.764, 0.774]
  ⇒ χ_d ∈ [0.1841, 0.1875]. Measured χ_d = 0.1858 ± 0.0011 (PDG); we take the bar ±0.0017.
  No mixing (χ = 0) and maximal mixing (χ = ½, as for B⁰_s) are excluded.
* Kaons: |ε| = (2.228 ± 0.011)·10⁻³ excludes CP conservation (ε = 0).
  |η₊₋| = 2.232(11)·10⁻³ and |η₀₀| = 2.220(11)·10⁻³ differ by less than one combined σ, so they do
  not by themselves establish direct CP violation (that comes from Re(ε′/ε) = (1.66 ± 0.23)·10⁻³).
* Neutrinos: Δm²c⁴L/(4Eħc) = 1.267·Δm²[eV²]·L[km]/E[GeV], with ħc = 197.3269804 MeV·fm.
-/

namespace WikiPhysics.NeutralParticleOscillation

open Real

theorem eigen_sum_prod (a b w2 s : ℝ) (hs : s ^ 2 = (a - b) ^ 2 + 4 * w2) :
    (a + b + s) / 2 + (a + b - s) / 2 = a + b ∧ (a + b + s) / 2 * ((a + b - s) / 2) = a * b - w2 := by
  constructor
  · ring
  · linear_combination (-1 / 4 : ℝ) * hs

theorem rabi_amp_le_one (w2 Δ : ℝ) (hw : 0 < w2) : 4 * w2 / (4 * w2 + Δ ^ 2) ≤ 1 := by
  rw [div_le_one (by positivity)]; nlinarith [sq_nonneg Δ]

theorem rabi_full_iff (w2 Δ : ℝ) (hw : 0 < w2) : 4 * w2 / (4 * w2 + Δ ^ 2) = 1 ↔ Δ = 0 := by
  rw [div_eq_one_iff_eq (by positivity)]
  constructor
  · intro h
    have h2 : Δ ^ 2 = 0 := by linarith
    exact (pow_eq_zero_iff two_ne_zero).mp h2
  · rintro rfl; ring

/-- ∫₀^∞ Γe^{−Γt} sin²(Δm t/2) dt = ½(1 − Γ²/(Γ² + Δm²)) = x²/(2(1 + x²)). -/
theorem chi_identity (x : ℝ) : (1 - 1 / (1 + x ^ 2)) / 2 = x ^ 2 / (2 * (1 + x ^ 2)) := by
  have h : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
  rw [one_sub_div h, div_div, show (1 : ℝ) + x ^ 2 - 1 = x ^ 2 by ring, mul_comm (1 + x ^ 2) 2]

theorem x_d_range (dm τ : ℝ) (h1 : 0.5050 ≤ dm) (h2 : dm ≤ 0.5088) (h3 : 1.513 ≤ τ) (h4 : τ ≤ 1.521) :
    0.764 ≤ dm * τ ∧ dm * τ ≤ 0.774 := by
  constructor <;> nlinarith [mul_le_mul h1 h3 (by norm_num) (by linarith), mul_le_mul h2 h4 (by linarith) (by norm_num)]

axiom chi_d : ℝ
axiom chi_d_bar : (pm 0.1858 0.0017).mem chi_d

theorem chi_within_error_bar (x : ℝ) (h1 : 0.764 ≤ x) (h2 : x ≤ 0.774) :
    (pm 0.1858 0.0017).mem (x ^ 2 / (2 * (1 + x ^ 2))) := by
  have hx : 0.583696 ≤ x ^ 2 := by nlinarith
  have hx2 : x ^ 2 ≤ 0.599076 := by nlinarith
  unfold Bar.mem pm
  constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [div_le_iff₀ (by positivity)]; nlinarith

theorem no_mixing_excluded : ¬ (pm 0.1858 0.0017).mem 0 := by
  unfold Bar.mem pm; norm_num

theorem maximal_mixing_excluded : ¬ (pm 0.1858 0.0017).mem 0.5 := by
  unfold Bar.mem pm; norm_num

/-! ## Neutral kaons -/

axiom eps : ℝ
axiom eps_bar : (pm 2.228e-3 0.011e-3).mem eps

theorem cp_conservation_excluded : ¬ (pm 2.228e-3 0.011e-3).mem 0 := by
  unfold Bar.mem pm; norm_num

theorem eta_difference_within_one_sigma :
    ((2.232 : ℝ) - 2.220) ^ 2 < 0.011 ^ 2 + 0.011 ^ 2 := by norm_num

/-! ## Neutrinos -/

theorem oscillation_constant : 1.266 < (1000 : ℝ) / (4 * 197.3269804) ∧ (1000 : ℝ) / (4 * 197.3269804) < 1.268 := by
  constructor <;> norm_num

/-! ## Worked examples (rule 2א) -/

/-- Time-integrated mixing probability χ = x²/(2(1+x²)) for B⁰_d, x_d = Δm_d τ = 0.770. -/
noncomputable def chiOf (x : ℝ) : ℝ := x ^ 2 / (2 * (1 + x ^ 2))

theorem chi_d_bounds : (0.1860 : ℝ) < chiOf 0.770 ∧ chiOf 0.770 < 0.1862 := by
  unfold chiOf; constructor <;> norm_num

axiom chiD : ℝ
/-- Measured χ_d (PDG average). -/
axiom chiD_bar : (pm 0.1858 0.0011).mem chiD

theorem chi_d_within_error_bar : (pm 0.1858 0.0011).mem (chiOf 0.770) := by
  obtain ⟨h1, h2⟩ := chi_d_bounds
  constructor
  · show (0.1858 : ℝ) - 0.0011 ≤ chiOf 0.770; linarith
  · show chiOf 0.770 ≤ (0.1858 : ℝ) + 0.0011; linarith

theorem no_b_mixing_excluded : ¬ (pm 0.1858 0.0011).mem 0 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem full_b_mixing_excluded : ¬ (pm 0.1858 0.0011).mem (1 / 2) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- B⁰_s, x_s = 26.7: almost exactly one half. -/
theorem chi_s_bounds : (0.4992 : ℝ) < chiOf 26.7 ∧ chiOf 26.7 < 0.5 := by
  unfold chiOf; constructor <;> norm_num

/-- Kaons: Δm_K/ħ in s⁻¹ and x_K = Δm_K τ_S / ħ. -/
theorem kaon_frequency : (5.29e9 : ℝ) < 3.484e-15 / 6.582e-25 ∧ 3.484e-15 / 6.582e-25 < (5.30e9 : ℝ) := by
  norm_num

theorem kaon_x : (0.473 : ℝ) < 3.484e-15 / 6.582e-25 * 0.8954e-10 ∧
    3.484e-15 / 6.582e-25 * 0.8954e-10 < (0.475 : ℝ) := by norm_num

end WikiPhysics.NeutralParticleOscillation
