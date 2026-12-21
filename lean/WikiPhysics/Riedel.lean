import WikiPhysics.Basic

/-!
# Riedel — uranium glass, lighthouse range, regenerative furnaces

* Experimental axiom: the standard atomic weight of uranium, Ar(U) = 238.02891 ± 0.00003
  (CIAAW/IUPAC); uranium colours the "Annagelb" and "Annagrün" glasses attributed to Josef Riedel.
* Within (honest note: a consistency check with the IUPAC isotopic abundances and AME masses,
  not an independent measurement): 0.000054·m(²³⁴U) + 0.007204·m(²³⁵U) + 0.992742·m(²³⁸U).
* Excluded: pure ²³⁸U (238.0508), pure ²³⁵U (235.0439) and the round value 238.
* Calculations: geometric range √(2Rh) of a lighthouse light (32 km needs ≈ 80 m for an
  observer at sea level); fuel saving 1 − η₀/η of a regenerative furnace in a simple heat
  balance (flue 1400 °C, adiabatic 2000 °C; 600 °C preheat saves half the fuel); the 1880
  production sum 2100 + 2000 + 900 = 5000 t; photon energy of the green uranyl emission.
-/

namespace WikiPhysics.Riedel

axiom arU : ℝ
axiom ciaaw_uranium : (pm 238.02891 0.00003).mem arU

def isotopicMean : ℝ := 0.000054 * 234.0409523 + 0.007204 * 235.0439301 + 0.992742 * 238.0507884

theorem isotopic_mean_within_error_bar : (pm 238.02891 0.00003).mem isotopicMean := by
  unfold isotopicMean pm Bar.mem; constructor <;> norm_num

theorem abundances_sum_to_one : (0.000054 : ℝ) + 0.007204 + 0.992742 = 1 := by norm_num

theorem pure_u238_excluded : ¬ (pm 238.02891 0.00003).mem (238.0507884 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem pure_u235_excluded : ¬ (pm 238.02891 0.00003).mem (235.0439301 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem round_238_excluded : ¬ (pm 238.02891 0.00003).mem (238 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

/-- Height for a 32 km horizon: d²/(2R) between 80.3 and 80.4 m. -/
theorem lighthouse_height :
    (80.3 : ℝ) < 32000 ^ 2 / (2 * 6.371e6) ∧ (32000 : ℝ) ^ 2 / (2 * 6.371e6) < 80.4 := by
  constructor <;> norm_num

/-- 80.4 m of height indeed gives more than 32 km (squared form: 2Rh > d²). -/
theorem horizon_check : (32000 : ℝ) ^ 2 < 2 * 6.371e6 * 80.4 := by norm_num

/-- Regenerator: η₀ = 1 − 1400/2000, η = 1 − (1400 − Tₐ)/2000; at Tₐ = 600 the saving is ½,
at 300 it is ⅓. -/
theorem regenerator_saving :
    (1 : ℝ) - (1 - 1400 / 2000) / (1 - (1400 - 600) / 2000) = 1 / 2 ∧
      (1 : ℝ) - (1 - 1400 / 2000) / (1 - (1400 - 300) / 2000) = 1 / 3 := by
  constructor <;> norm_num

theorem production_1880 : (2100 : ℝ) + 2000 + 900 = 5000 := by norm_num

/-- Green uranyl emission at 520 nm: photon energy between 2.38 and 2.39 eV. -/
theorem uranyl_photon :
    (2.38 : ℝ) < h * c / (520e-9 * e) ∧ h * c / (520e-9 * e) < (2.39 : ℝ) := by
  unfold h c e; constructor <;> norm_num

end WikiPhysics.Riedel
