import WikiPhysics.Basic

/-!
# Tin-glazing — opacity by scattering, glaze composition and crazing

* Experimental axiom: the standard atomic weight of zirconium (zircon and zirconia replaced tin
  oxide as glaze opacifiers), Ar(Zr) = 91.224 ± 0.002 (CIAAW/IUPAC).
* Within (honest note: a consistency check of the IUPAC isotopic abundances and AME masses,
  not an independent measurement): the abundance-weighted mean of ⁹⁰Zr, ⁹¹Zr, ⁹²Zr, ⁹⁴Zr, ⁹⁶Zr.
* Excluded: pure ⁹⁰Zr and the round values 91 and 92.
* Calculations: Seger unity checks of the two quoted glazes; volume fraction of 6 wt% SnO₂ in a
  glaze of density 3.0; photon mean free path 1/(Nσ) and number of scattering lengths in a
  0.3 mm glaze; crazing stress E·Δα·ΔT/(1−ν); CO₂ released by the calcium carbonate of an
  unfired calcareous body (0.785 kg per kg CaO).
-/

namespace WikiPhysics.TinGlazing

axiom arZr : ℝ
axiom ciaaw_zirconium : (pm 91.224 0.002).mem arZr

def isotopicMean : ℝ :=
  0.5145 * 89.9046977 + 0.1122 * 90.9056396 + 0.1715 * 91.9050347 + 0.1738 * 93.9063108 +
    0.0280 * 95.9082714

theorem isotopic_mean_within_error_bar : (pm 91.224 0.002).mem isotopicMean := by
  unfold isotopicMean pm Bar.mem; constructor <;> norm_num

theorem abundances_sum_to_one : (0.5145 : ℝ) + 0.1122 + 0.1715 + 0.1738 + 0.0280 = 1 := by norm_num

theorem pure_zr90_excluded : ¬ (pm 91.224 0.002).mem (89.9046977 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem round_91_excluded : ¬ (pm 91.224 0.002).mem (91 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem round_92_excluded : ¬ (pm 91.224 0.002).mem (92 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

/-- Seger formulae: the fluxes (RO) of both quoted glazes add up to one. -/
theorem seger_islamic : (0.32 : ℝ) + 0.32 + 0.03 + 0.29 + 0.04 = 1 := by norm_num
theorem seger_early20th : (0.52 : ℝ) + 0.16 + 0.03 + 0.29 = 1 := by norm_num

/-- 6 wt% SnO₂ (density 6.95) in a glaze of density 3.0 occupies 2.68–2.69 % of the volume. -/
theorem tin_volume_fraction :
    (0.0268 : ℝ) < (0.06 / 6.95) / (0.06 / 6.95 + 0.94 / 3.0) ∧
    ((0.06 / 6.95) / (0.06 / 6.95 + 0.94 / 3.0) : ℝ) < 0.0269 := by
  constructor <;> norm_num

/-- With N = 0.41 µm⁻³ and σ = 0.50 µm², the mean free path 1/(Nσ) is 4.8–4.9 µm. -/
theorem mean_free_path : (4.8 : ℝ) < 1 / (0.41 * 0.50) ∧ (1 / (0.41 * 0.50) : ℝ) < 4.9 := by
  constructor <;> norm_num

/-- A 300 µm glaze is then more than 60 scattering lengths thick. -/
theorem many_scattering_lengths : (60 : ℝ) < 300 * (0.41 * 0.50) := by norm_num

/-- Glaze stress for E = 70 GPa, Δα = 10⁻⁶ /K, ΔT = 600 K, ν = 0.22: 53.8–53.9 MPa. -/
theorem crazing_stress :
    (53.8e6 : ℝ) < 70e9 * 1e-6 * 600 / 0.78 ∧ (70e9 * 1e-6 * 600 / 0.78 : ℝ) < 53.9e6 := by
  constructor <;> norm_num

/-- CaCO₃ → CaO + CO₂ releases 44.01/56.077 = 0.784–0.785 kg CO₂ per kg CaO. -/
theorem co2_per_cao : (0.784 : ℝ) < 44.01 / 56.077 ∧ (44.01 / 56.077 : ℝ) < 0.785 := by
  constructor <;> norm_num

end WikiPhysics.TinGlazing
