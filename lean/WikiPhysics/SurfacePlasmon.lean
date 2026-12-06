import WikiPhysics.Basic

/-!
# Surface plasmon — worked numbers

* free-electron plasma energy of magnesium: n = 2·1738/0.024305·N_A ≈ 8.613 × 10²⁸ m⁻³,
  (ħω_p)² = ħ²n/(ε₀mₑ) (in eV²) ≈ 118.75, so ħω_p ≈ 10.90 eV; Ritchie's surface plasmon ħω_p/√2 ≈ 7.71 eV;
* Andersson et al. (J. Chem. Phys. 2011), photoelectron spectroscopy of free Mg clusters:
  bulk 11.0 ± 0.4 eV, surface 7.5 ± 0.4 eV. Both free-electron values are inside the bars; the sphere
  (Fröhlich) value ħω_p/√3 ≈ 6.29 eV and "no lowering at the surface" (10.90 eV) are excluded for the
  surface mode;
* thin film: tanh x/(1 + tanh x) = (1 − e^{−2x})/2;
* SPP on gold at 633 nm (ε = −11.6 + 1.2i, air): k_sp²/k₀² = (124.4 + 1.2i)/113.8;
* gold nanosphere in water: ħω = 9.0/√(9.84 + 2·1.777) eV ≈ 2.459 eV → 504 nm.
-/

namespace WikiPhysics.SurfacePlasmon

noncomputable def nMg : ℝ := 2 * 1738 / 0.024305 * NA
noncomputable def Esq : ℝ := (1.054571817e-34) ^ 2 * nMg / (8.8541878188e-12 * 9.1093837139e-31)

theorem nMg_value : (8.612e28 : ℝ) < nMg ∧ nMg < 8.613e28 := by
  unfold nMg NA; constructor <;> norm_num

theorem Esq_value : (118.7 : ℝ) < Esq ∧ Esq < 118.8 := by
  unfold Esq nMg NA; constructor <;> norm_num

axiom Ebulk_exp : ℝ
axiom Ebulk_measured : (pm 11.0 0.4).mem Ebulk_exp
axiom Esurf_exp : ℝ
axiom Esurf_measured : (pm 7.5 0.4).mem Esurf_exp

theorem bulk_within_error_bar : (pm 11.0 0.4).mem (Real.sqrt Esq) := by
  obtain ⟨h1, h2⟩ := Esq_value
  constructor
  · show (11.0:ℝ) - 0.4 ≤ Real.sqrt Esq
    exact le_of_lt ((Real.lt_sqrt (by norm_num)).mpr (by nlinarith))
  · show Real.sqrt Esq ≤ (11.0:ℝ) + 0.4
    exact le_of_lt ((Real.sqrt_lt' (by norm_num)).mpr (by nlinarith))

theorem surface_within_error_bar : (pm 7.5 0.4).mem (Real.sqrt (Esq / 2)) := by
  obtain ⟨h1, h2⟩ := Esq_value
  constructor
  · show (7.5:ℝ) - 0.4 ≤ Real.sqrt (Esq / 2)
    exact le_of_lt ((Real.lt_sqrt (by norm_num)).mpr (by nlinarith))
  · show Real.sqrt (Esq / 2) ≤ (7.5:ℝ) + 0.4
    exact le_of_lt ((Real.sqrt_lt' (by norm_num)).mpr (by nlinarith))

theorem sphere_excluded : ¬ (pm 7.5 0.4).mem (Real.sqrt (Esq / 3)) := by
  obtain ⟨h1, h2⟩ := Esq_value
  rintro ⟨hl, _⟩
  change (7.5:ℝ) - 0.4 ≤ Real.sqrt (Esq / 3) at hl
  have : Real.sqrt (Esq / 3) < 6.4 := (Real.sqrt_lt' (by norm_num)).mpr (by nlinarith)
  linarith

theorem no_lowering_excluded : ¬ (pm 7.5 0.4).mem (Real.sqrt Esq) := by
  obtain ⟨h1, h2⟩ := Esq_value
  rintro ⟨_, hu⟩
  change Real.sqrt Esq ≤ (7.5:ℝ) + 0.4 at hu
  have : (10.8 : ℝ) < Real.sqrt Esq := (Real.lt_sqrt (by norm_num)).mpr (by nlinarith)
  linarith

/-- tanh x/(1+tanh x) = (1 − e^{−2x})/2, written with t = eˣ > 0. -/
theorem thin_film_identity (t : ℝ) (ht : 0 < t) :
    ((t - 1/t) / (t + 1/t)) / (1 + (t - 1/t) / (t + 1/t)) = (1 - 1/t^2) / 2 := by
  have h1 : t + 1/t ≠ 0 := by positivity
  field_simp; ring

theorem spp_gold_air : (-11.6 : ℝ) * (-10.6) + 1.2 * 1.2 = 124.4 ∧ (-10.6 : ℝ) ^ 2 + 1.2 ^ 2 = 113.8 ∧
    (1.0931 : ℝ) < 124.4 / 113.8 ∧ (124.4 : ℝ) / 113.8 < 1.0932 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem gold_sphere_water : (2.459 : ℝ) ^ 2 < 9.0 ^ 2 / (9.84 + 2 * 1.776889) ∧
    (9.0 : ℝ) ^ 2 / (9.84 + 2 * 1.776889) < 2.460 ^ 2 ∧
    (504.0 : ℝ) < 1239.84 / 2.4600 ∧ (1239.84 : ℝ) / 2.4590 < 504.3 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem propagation_length : (9.98 : ℝ) < 1 / (2 * 0.050054) ∧ (1 : ℝ) / (2 * 0.050054) < 9.99 := by
  constructor <;> norm_num

end WikiPhysics.SurfacePlasmon
