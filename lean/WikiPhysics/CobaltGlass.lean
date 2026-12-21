import WikiPhysics.Basic

/-!
# Cobalt glass — the atomic weight of cobalt, and how little of it colours glass

* Experimental axiom: standard atomic weight of cobalt, A_r(Co) = 58.933 194(3)
  (IUPAC/CIAAW, revised 2017). Cobalt is monoisotopic.
* Within (consistency — the standard value is taken from it): the atomic mass of the only
  stable nuclide, m(⁵⁹Co) = 58.933 194 29 u (AME). Also within: the pre-2017 value
  58.933 195.
* Excluded: the older handbook value 58.933 20, nickel 58.6934 and iron 55.845. From the
  axiom: cobalt is heavier than nickel although Z(Co) = 27 < Z(Ni) = 28 — one of the
  "inversions" that ordering by atomic weight gets wrong and ordering by Z (Moseley) fixes.
* Calculations: molar mass of CoO (74.93–74.94); concentration of Co²⁺ in a glass with
  0.01 wt% CoO, ρ = 2.5 g/cm³ (3.33–3.34 mmol/L); Beer–Lambert absorbance for ε = 150
  L mol⁻¹ cm⁻¹ and 3 mm (0.150–0.151); photon energy at 590 nm (2.10–2.11 eV) and at
  the potassium line 766.5 nm (1.61–1.62 eV); the tetrahedral/octahedral crystal-field
  ratio 4/9.
-/

namespace WikiPhysics.CobaltGlass

axiom arCo : ℝ
axiom ciaaw2017 : (pm 58.933194 0.000003).mem arCo

theorem nuclide_mass_within_error_bar : (pm 58.933194 0.000003).mem (58.93319429 : ℝ) := by
  constructor <;> norm_num

theorem pre2017_value_within_error_bar : (pm 58.933194 0.000003).mem (58.933195 : ℝ) := by
  constructor <;> norm_num

theorem old_handbook_value_excluded : ¬ (pm 58.933194 0.000003).mem (58.93320 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

theorem nickel_excluded : ¬ (pm 58.933194 0.000003).mem (58.6934 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

theorem iron_excluded : ¬ (pm 58.933194 0.000003).mem (55.845 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

/-- From the axiom: cobalt (Z = 27) is heavier than nickel (Z = 28, 58.6934(4)). -/
theorem cobalt_heavier_than_nickel : 58.6934 + 0.0004 < arCo := by
  have h := ciaaw2017.1; norm_num at h ⊢; linarith

noncomputable def mCoO : ℝ := 58.933194 + 15.999

theorem coo_molar_mass : 74.93 < mCoO ∧ mCoO < 74.94 := by
  unfold mCoO; constructor <;> norm_num

/-- mol/L of Co²⁺: 0.01 wt% of 2500 g/L. -/
noncomputable def conc : ℝ := 0.0001 * 2500 / mCoO

theorem concentration_window : 3.33e-3 < conc ∧ conc < 3.34e-3 := by
  unfold conc mCoO; constructor <;> norm_num

theorem absorbance_window : 0.150 < 150 * conc * 0.3 ∧ 150 * conc * 0.3 < 0.151 := by
  unfold conc mCoO; constructor <;> norm_num

theorem photon_590nm_eV : 2.10 < h * c / (590e-9 * e) ∧ h * c / (590e-9 * e) < 2.11 := by
  unfold h c e; constructor <;> norm_num

theorem photon_766nm_eV : 1.61 < h * c / (766.5e-9 * e) ∧ h * c / (766.5e-9 * e) < 1.62 := by
  unfold h c e; constructor <;> norm_num

/-- Point-charge crystal field: Δ_tet = (4/9) Δ_oct. For Δ_oct = 9 (any unit), Δ_tet = 4. -/
theorem tetrahedral_ratio : (4 / 9 : ℝ) * 9 = 4 := by norm_num

end WikiPhysics.CobaltGlass
