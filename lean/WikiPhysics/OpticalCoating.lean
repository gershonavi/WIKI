import WikiPhysics.Basic

/-!
# Optical coating — Fresnel, quarter-wave layers, dielectric mirrors, metals, ITO

* Experimental axiom: the standard atomic weight of titanium, Ar(Ti) = 47.867 ± 0.001
  (CIAAW/IUPAC); TiO₂ is the classic high-index coating material.
* Within (honest note: a consistency check with the IUPAC isotopic abundances and AME masses,
  not an independent measurement): the abundance-weighted mean of ⁴⁶Ti … ⁵⁰Ti.
* Excluded: pure ⁴⁸Ti (47.948), the round value 48 and 47.88 (the pre-1993 value 47.88(3)
  rounded, outside today's bar).
* Calculations: normal-incidence Fresnel reflectance of glass (4.0 % and 4.26 %); a thick
  intermediate layer (≈ 2 %); a quarter-wave MgF₂ layer on n = 1.52 (1.26 %) and on n = 1.9
  (essentially zero); the quarter-wave stack formula with eight TiO₂/MgF₂ pairs (> 99.96 %);
  the EUV Bragg period λ/2; the reflectance of aluminium from its complex index; ITO sheet
  resistance ρ/t.
-/

namespace WikiPhysics.OpticalCoating

axiom arTi : ℝ
axiom ciaaw_titanium : (pm 47.867 0.001).mem arTi

def isotopicMean : ℝ :=
  0.0825 * 45.95262772 + 0.0744 * 46.95175879 + 0.7372 * 47.94794198 +
    0.0541 * 48.94786568 + 0.0518 * 49.94478689

theorem isotopic_mean_within_error_bar : (pm 47.867 0.001).mem isotopicMean := by
  unfold isotopicMean pm Bar.mem; constructor <;> norm_num

theorem abundances_sum_to_one : (0.0825 : ℝ) + 0.0744 + 0.7372 + 0.0541 + 0.0518 = 1 := by norm_num

theorem pure_ti48_excluded : ¬ (pm 47.867 0.001).mem (47.94794198 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem round_48_excluded : ¬ (pm 47.867 0.001).mem (48 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem old_47_88_excluded : ¬ (pm 47.867 0.001).mem (47.88 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

/-- Fresnel at normal incidence: ((n − 1)/(n + 1))². -/
theorem fresnel_glass :
    ((1.5 - 1) / (1.5 + 1) : ℝ) ^ 2 = 0.04 ∧
      (0.0425 : ℝ) < ((1.52 - 1) / (1.52 + 1)) ^ 2 ∧ ((1.52 - 1) / (1.52 + 1) : ℝ) ^ 2 < 0.0426 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Thick intermediate layer n = 1.22 on n = 1.5 (incoherent sum of two interfaces): ≈ 2 %. -/
theorem rayleigh_layer :
    (0.0204 : ℝ) < ((1.22 - 1) / (1.22 + 1)) ^ 2 + ((1.5 - 1.22) / (1.5 + 1.22)) ^ 2 ∧
      ((1.22 - 1) / (1.22 + 1) : ℝ) ^ 2 + ((1.5 - 1.22) / (1.5 + 1.22)) ^ 2 < 0.0205 := by
  constructor <;> norm_num

/-- Quarter-wave layer: R = ((n₀nₛ − n₁²)/(n₀nₛ + n₁²))². MgF₂ on 1.52: 1.26 %; on 1.9: < 10⁻⁵. -/
theorem quarter_wave_mgf2 :
    (0.0125 : ℝ) < ((1.52 - 1.38 ^ 2) / (1.52 + 1.38 ^ 2)) ^ 2 ∧
      ((1.52 - 1.38 ^ 2) / (1.52 + 1.38 ^ 2) : ℝ) ^ 2 < 0.0127 ∧
      ((1.9 - 1.38 ^ 2) / (1.9 + 1.38 ^ 2) : ℝ) ^ 2 < 0.00001 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Eight quarter-wave pairs (nH = 2.4, nL = 1.38) on nₛ = 1.52: Y = (nH/nL)^16·nₛ, R = ((1 − Y)/(1 + Y))² > 0.9996. -/
theorem eight_pair_mirror :
    (0.9996 : ℝ) < ((1 - (2.4 / 1.38) ^ 16 * 1.52) / (1 + (2.4 / 1.38) ^ 16 * 1.52)) ^ 2 := by
  norm_num

/-- EUV multilayer at 13.5 nm, normal incidence: period λ/2 = 6.75 nm. -/
theorem euv_period : (13.5 : ℝ) / 2 = 6.75 := by norm_num

/-- Aluminium at 550 nm, ñ = 0.96 + 6.69i: R = ((n−1)² + k²)/((n+1)² + k²) ≈ 0.921. -/
theorem aluminium_reflectance :
    (0.92 : ℝ) < ((0.96 - 1) ^ 2 + 6.69 ^ 2) / ((0.96 + 1) ^ 2 + 6.69 ^ 2) ∧
      ((0.96 - 1) ^ 2 + 6.69 ^ 2) / ((0.96 + 1) ^ 2 + 6.69 ^ 2) < (0.922 : ℝ) := by
  constructor <;> norm_num

/-- ITO: ρ = 2 × 10⁻⁶ Ω·m, t = 100 nm gives 20 Ω per square. -/
theorem ito_sheet_resistance : (2e-6 : ℝ) / 100e-9 = 20 := by norm_num

end WikiPhysics.OpticalCoating
