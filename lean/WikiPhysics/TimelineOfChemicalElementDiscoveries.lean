import WikiPhysics.Basic

/-!
# Timeline of chemical element discoveries — the atomic weight of germanium (eka-silicon)

* Experimental axiom: the standard atomic weight of germanium, A_r(Ge) = 72.630 ± 0.008
  (IUPAC Commission on Isotopic Abundances and Atomic Weights). The bar is the CIAAW
  uncertainty, which covers the measured spread of isotopic composition.
* Within (consistency check): the mass-weighted mean over the five stable/primordial isotopes,
  with the representative isotopic composition 20.57 % ⁷⁰Ge, 27.45 % ⁷²Ge, 7.75 % ⁷³Ge,
  36.50 % ⁷⁴Ge, 7.73 % ⁷⁶Ge and the atomic masses of the isotopes, gives 72.6276.
* Excluded: Mendeleev's 1871 prediction for eka-silicon (72) and Winkler's 1886 first
  determination (72.32).
* Calculation: Mendeleev-style interpolation of the density from the four neighbours in the
  periodic table (Si 2.33, Sn 7.29, Ga 5.91, As 5.73 g/cm³) gives 5.315 g/cm³, within 0.01 of the
  modern 5.323 g/cm³.
* Calculation (Moseley's law): the Kα energy (3/4)·Ry·(Z−1)² for Z = 43 is between 17.9 and
  18.1 keV — the line that showed element 43 was missing.
-/

namespace WikiPhysics.TimelineOfChemicalElementDiscoveries

axiom ArGe : ℝ
axiom ciaaw : (pm 72.630 0.008).mem ArGe

/-- Isotope-weighted mean atomic weight of germanium. -/
noncomputable def isotopicMean : ℝ :=
  0.2057 * 69.9242490 + 0.2745 * 71.9220758 + 0.0775 * 72.9234590 +
  0.3650 * 73.9211778 + 0.0773 * 75.9214027

theorem isotopic_mean_within_error_bar : (pm 72.630 0.008).mem isotopicMean := by
  unfold isotopicMean; constructor <;> norm_num

theorem abundances_sum_to_one : (0.2057 + 0.2745 + 0.0775 + 0.3650 + 0.0773 : ℝ) = 1 := by
  norm_num

theorem mendeleev_1871_excluded : ¬ (pm 72.630 0.008).mem (72 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

theorem winkler_1886_excluded : ¬ (pm 72.630 0.008).mem (72.32 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

/-- Mean of the densities of the four neighbours of germanium, g/cm³. -/
noncomputable def interpolatedDensity : ℝ := (2.33 + 7.29 + 5.91 + 5.73) / 4

theorem density_interpolation_close : |interpolatedDensity - 5.323| < 0.01 := by
  unfold interpolatedDensity; rw [abs_lt]; constructor <;> norm_num

/-- Moseley Kα energy in eV for atomic number Z (Rydberg energy 13.6057 eV). -/
noncomputable def moseleyKalpha (Z : ℝ) : ℝ := 3 / 4 * 13.6057 * (Z - 1) ^ 2

theorem element_43_kalpha : 17900 < moseleyKalpha 43 ∧ moseleyKalpha 43 < 18100 := by
  unfold moseleyKalpha; constructor <;> norm_num

end WikiPhysics.TimelineOfChemicalElementDiscoveries
