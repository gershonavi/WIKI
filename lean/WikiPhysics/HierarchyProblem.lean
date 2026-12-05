import WikiPhysics.Basic

/-!
# Hierarchy problem

Checks for the Hebrew article "בעיית ההיררכיה" (natural units, GeV):

* the ratio of the Fermi constant to Newton's constant, `G_F/G_N = 1.1663788×10⁻⁵ / 6.70883×10⁻³⁹`,
  is 1.7×10³³ (not 10²⁴);
* `(M_Pl/m_H)² > 9×10³³`;
* one Dirac fermion with Yukawa coupling `λ_f` and two complex scalars with `λ_S = |λ_f|²` cancel the
  quadratic correction: `−λ_f²/(8π²) + 2λ_S/(16π²) = 0`;
* the top loop (three colours, `y_t = 0.992`) at a cutoff of 10 TeV gives `|Δm_H²| ≈ 3.74×10⁶ GeV²`,
  so `m_H²` is less than 0.5 % of it;
* large extra dimensions: matching `1/(M_Pl² r²) = 1/(M*^{2+δ} r² n^δ)` gives `M_Pl² = M*^{2+δ} n^δ`; for
  δ = 2 and `M* = 1 TeV`, `n = M_Pl/M*²` is 2.4 mm, larger than the 38.6 μm to which Newton's law is tested;
* the Higgs vacuum value from the measured Fermi constant (an axiom with its error bar),
  `v = (√2 G_F)^{−1/2}`, satisfies 246.21 < v < 246.23 GeV.
-/

namespace WikiPhysics.HierarchyProblem

open WikiPhysics

theorem weak_over_gravity : (1.7e33 : ℝ) < 1.1663788e-5 / 6.70883e-39 ∧ 1.1663788e-5 / 6.70883e-39 < (1.8e33 : ℝ) := by
  norm_num

theorem planck_over_higgs : (9e33 : ℝ) < (1.221e19 / 125.2) ^ 2 := by norm_num

theorem susy_cancellation (lf : ℝ) (hπ : Real.pi ≠ 0) :
    -(lf ^ 2) / (8 * Real.pi ^ 2) + 2 * (lf ^ 2) / (16 * Real.pi ^ 2) = 0 := by
  field_simp; ring

theorem top_loop_10TeV : (3.7e6 : ℝ) < 3 * 0.992 ^ 2 / (8 * Real.pi ^ 2) * 1e8 ∧
    3 * 0.992 ^ 2 / (8 * Real.pi ^ 2) * 1e8 < (3.8e6 : ℝ) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp1 : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have hp2 : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := pow_lt_pow_left₀ h2 Real.pi_pos.le (by norm_num)
  have hpos : 0 < Real.pi ^ 2 := by positivity
  constructor
  · rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith

theorem higgs_fraction : (125.2 : ℝ) ^ 2 / 3.7e6 < 0.005 := by norm_num

/-- Flux matching for large extra dimensions. -/
theorem add_matching (MPl Ms n r : ℝ) (δ : ℕ) (hr : r ≠ 0) (hn : n ≠ 0) (hM : Ms ≠ 0)
    (h : MPl ^ 2 = Ms ^ (2 + δ) * n ^ δ) :
    1 / (MPl ^ 2 * r ^ 2) = 1 / (Ms ^ (2 + δ) * r ^ 2 * n ^ δ) := by
  rw [h]; ring

theorem add_two_dims : (2.4e-3 : ℝ) < 1.221e19 / (1e3) ^ 2 * 1.97327e-16 ∧
    1.221e19 / (1e3) ^ 2 * 1.97327e-16 < (2.5e-3 : ℝ) ∧
    (38.6e-6 : ℝ) < 1.221e19 / (1e3) ^ 2 * 1.97327e-16 := by
  norm_num

/-- Fermi constant from the muon lifetime (GeV⁻²). -/
axiom GF_meas : ℝ
axiom GF_meas_bar : (pm 1.1663788e-5 6e-12).mem GF_meas

theorem vev_from_GF (GF v : ℝ) (hGF : (pm 1.1663788e-5 6e-12).mem GF) (hv : 0 < v)
    (h : v ^ 2 = 1 / (Real.sqrt 2 * GF)) : 246.21 < v ∧ v < 246.23 := by
  obtain ⟨g1, g2⟩ := hGF
  simp only [pm] at g1 g2
  have s1 : (1.41421 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt 2 < (1.41422 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hGFpos : 0 < GF := by linarith
  have hP1 : (1.41421 : ℝ) * (1.1663788e-5 - 6e-12) ≤ Real.sqrt 2 * GF := by
    nlinarith [mul_nonneg (sub_nonneg.2 s1.le) (sub_nonneg.2 g1)]
  have hP2 : Real.sqrt 2 * GF ≤ (1.41422 : ℝ) * (1.1663788e-5 + 6e-12) := by
    nlinarith [mul_nonneg (sub_nonneg.2 s2.le) (sub_nonneg.2 g2)]
  have hprod : 0 < Real.sqrt 2 * GF := by positivity
  have lo : (246.21 : ℝ) ^ 2 < v ^ 2 := by
    rw [h, lt_div_iff₀ hprod]; nlinarith
  have hi : v ^ 2 < (246.23 : ℝ) ^ 2 := by
    rw [h, div_lt_iff₀ hprod]; nlinarith
  constructor <;> nlinarith

end WikiPhysics.HierarchyProblem
