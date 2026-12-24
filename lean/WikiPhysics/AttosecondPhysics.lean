import WikiPhysics.Basic

/-!
# Attosecond physics — the 1s–2p beat period of hydrogen

A superposition of the 1s and 2p states of hydrogen oscillates with period T = h/ΔE.
Since ΔE = hc/λ for the Lyman-α line, T = λ/c: the attosecond time scale follows directly
from a spectroscopic wavelength.

* Constants taken as given (CODATA 2018): R_∞ = 10 973 731.568 160 m⁻¹,
  m_p/mₑ = 1836.152 673 43; c exact (SI).
* Experimental axiom: vacuum wavelength of hydrogen Lyman-α, about 121.567 nm, with *our*
  bar ± 0.002 nm (wide enough to hold the fine-structure components).
* `bohr_within`: Bohr's formula with the reduced mass, λ = 4(1 + mₑ/m_p)/(3R_∞), is inside;
* `infinite_mass_excluded`: the formula with an infinitely heavy nucleus is outside;
* `period_attoseconds`: every wavelength in the bar gives a beat period λ/c between
  405 and 406 as.
-/

namespace WikiPhysics.AttosecondPhysics

def Rinf : ℝ := 10973731.568160

/-- Lyman-α wavelength in nm for electron-to-nucleus mass ratio `r`. -/
noncomputable def lamLya (r : ℝ) : ℝ := 4 * (1 + r) / (3 * Rinf) * 1e9

def lamBar : Bar := ⟨121.565, 121.569⟩
axiom lamLyman : ℝ
axiom lamLyman_measured : lamBar.mem lamLyman

theorem bohr_within : lamBar.mem (lamLya (1 / 1836.15267343)) := by
  unfold lamBar lamLya Rinf
  constructor <;> norm_num

theorem infinite_mass_excluded : ¬ lamBar.mem (lamLya 0) := by
  unfold lamBar lamLya Rinf
  rintro ⟨h, -⟩; norm_num at h

/-- Beat period in attoseconds for a wavelength in nm. -/
noncomputable def periodAs (lamNm : ℝ) : ℝ := lamNm * 1e-9 / c * 1e18

theorem period_attoseconds (l : ℝ) (hl : lamBar.mem l) :
    405 < periodAs l ∧ periodAs l < 406 := by
  obtain ⟨h1, h2⟩ := hl
  norm_num [lamBar] at h1 h2
  unfold periodAs c
  constructor <;> linarith

end WikiPhysics.AttosecondPhysics
