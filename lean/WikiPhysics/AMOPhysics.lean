import WikiPhysics.Basic

/-!
# Atomic, molecular, and optical physics — the Hα line and the reduced mass

Bohr's model with a nucleus of finite mass gives, for the Balmer line n = 3 → 2,
1/λ = R_∞ (1/4 − 1/9) / (1 + mₑ/M), i.e. λ = 36 (1 + mₑ/M) / (5 R_∞).

* Constants taken as given (CODATA 2018): R_∞ = 10 973 731.568 160 m⁻¹,
  m_p/mₑ = 1836.152 673 43, m_d/mₑ = 3670.482 967 88.
* Experimental axiom: vacuum wavelength of hydrogen Hα, about 656.46 nm, with *our* bar
  656.44–656.49 nm (wide enough to contain the unresolved fine-structure components,
  which the Bohr formula ignores).
* `hydrogen_within`: the reduced-mass Bohr formula with the proton mass is inside the bar;
* `infinite_mass_excluded`: the formula with an infinitely heavy nucleus (R_∞ alone) is not;
* `deuterium_excluded`: the same formula with the deuteron mass (the isotope shift that
  revealed deuterium) is not.
-/

namespace WikiPhysics.AMOPhysics

def Rinf : ℝ := 10973731.568160

/-- Hα vacuum wavelength in nm for electron-to-nucleus mass ratio `r`. -/
noncomputable def lamH (r : ℝ) : ℝ := 36 * (1 + r) / (5 * Rinf) * 1e9

def lamBar : Bar := ⟨656.44, 656.49⟩
axiom lamHalpha : ℝ
axiom lamHalpha_measured : lamBar.mem lamHalpha

theorem hydrogen_within : lamBar.mem (lamH (1 / 1836.15267343)) := by
  unfold lamBar lamH Rinf
  constructor <;> norm_num

theorem infinite_mass_excluded : ¬ lamBar.mem (lamH 0) := by
  unfold lamBar lamH Rinf
  rintro ⟨h, -⟩; norm_num at h

theorem deuterium_excluded : ¬ lamBar.mem (lamH (1 / 3670.48296788)) := by
  unfold lamBar lamH Rinf
  rintro ⟨h, -⟩; norm_num at h

end WikiPhysics.AMOPhysics
