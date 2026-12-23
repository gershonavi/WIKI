import WikiPhysics.Basic

/-!
# 1/N expansion — auxiliary field, a solvable zero-dimensional model, and counting colours

* Experimental axiom: the π⁰ → γγ decay width measured by PrimEx-II,
  Γ = 7.802 ± 0.117 eV (Science 368 (2020) 506; statistical and systematic errors combined).
* Within: the anomaly prediction Γ = α² m_π³ N_c² /(576 π³ f_π²) with N_c = 3,
  α = 1/137.035999, m_π = 134.9768 MeV, f_π = 92.1 MeV lies in the bar (π³ is supplied as the
  hypothesis 31.006 < q < 31.007). This tests N_c = 3; it is the classic "counting colours" check.
* Excluded: N_c = 1 and N_c = 5 (Γ scales as N_c²).
* Calculations: completing the square for the auxiliary field F reproduces −λ(φ·φ)²/(8N);
  the large-N saddle of the zero-dimensional O(N) model, ρ = √3 − 1 for λ = 1, solves
  λρ² + 2ρ − 2 = 0; 't Hooft's Euler characteristic (planar N², torus N⁰); N² − 1 gluons.
-/

namespace WikiPhysics.LargeNExpansion

axiom gammaPi0 : ℝ
axiom primex2 : (pm 7.802 0.117).mem gammaPi0

/-- Numerator α²·m³·9/(576·f²)·10⁶ in eV·(π³ units), as a single constant. -/
noncomputable def anomalyNumerator : ℝ := (1 / 137.035999) ^ 2 * 134.9768 ^ 3 * 9 / (576 * 92.1 ^ 2) * 1e6

theorem anomaly_within_error_bar (q : ℝ) (hq : 31.006 < q ∧ q < 31.007) :
    (pm 7.802 0.117).mem (anomalyNumerator / q) := by
  unfold pm Bar.mem anomalyNumerator
  obtain ⟨h1, h2⟩ := hq
  have hpos : (0:ℝ) < q := by linarith
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith

/-- With N_c = 1 the width would be nine times smaller (about 0.86 eV): excluded. -/
theorem one_colour_excluded : ¬ (pm 7.802 0.117).mem (0.864 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

/-- With N_c = 5 it would be 25/9 times larger (about 21.6 eV): excluded. -/
theorem five_colours_excluded : ¬ (pm 7.802 0.117).mem (21.6 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

/-- Auxiliary field: ½F² − (g/2)F(φ·φ) = ½(F − g(φ·φ)/2)² − g²(φ·φ)²/8, so with g² = λ/N the
quartic term −λ(φ·φ)²/(8N) is recovered. -/
theorem auxiliary_field (F s g : ℝ) :
    F ^ 2 / 2 - g / 2 * F * s = (F - g * s / 2) ^ 2 / 2 - g ^ 2 * s ^ 2 / 8 := by ring

/-- Large-N saddle of the 0-dimensional O(N) model with λ = 1: ρ = √3 − 1 solves ρ² + 2ρ − 2 = 0. -/
theorem saddle (s : ℝ) (hs : s ^ 2 = 3) : (s - 1) ^ 2 + 2 * (s - 1) - 2 = 0 := by nlinarith

/-- 't Hooft: a diagram scales as N^χ with χ = V − E + F = 2 − 2g; sphere 2, torus 0. -/
theorem euler_planar : (2 : ℤ) - 2 * 0 = 2 := by norm_num
theorem euler_torus : (2 : ℤ) - 2 * 1 = 0 := by norm_num

/-- Non-planar corrections in QCD: 1/N² = 1/9 for N = 3; and N² − 1 = 8 gluons. -/
theorem qcd_suppression : (1 : ℝ) / 3 ^ 2 = 1 / 9 := by norm_num
theorem gluons : (3 : ℕ) ^ 2 - 1 = 8 := by norm_num

end WikiPhysics.LargeNExpansion
