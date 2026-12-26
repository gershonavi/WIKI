import WikiPhysics.Basic

/-!
# Spectral series (סדרה ספקטרלית)

What is checked here:
* `ritz_combination`: with term values `T(n) = R/n²`, the wavenumbers of two lines that share a
  level add up to the wavenumber of a third line (exact algebra).
* `lyman_balmer_ritz`: for hydrogen, `R_H(3/4) + R_H(5/36) = R_H(8/9)`
  (Lyman-α + Balmer-α = Lyman-β), and the three wavenumbers lie in
  (82258.1, 82258.3), (15232.9, 15233.1) and (97491.1, 97491.3) cm⁻¹, with
  `R_H = R_∞/(1 + mₑ/m_p)`, `R_∞ = 109 737.31568157 cm⁻¹`, `m_p/mₑ = 1836.152673426` (given numbers).
* `na_3s_defect`, `na_3p_defect`: for sodium, effective quantum numbers `n* = √(R/T)` with
  `R_Na = 109 734.697 cm⁻¹`, ionisation limit 41 449.451 cm⁻¹ and the 3p centre of gravity
  16 967.64 cm⁻¹ (level energies quoted from memory of the NIST tables):
  `n*(3s) ∈ (1.6270, 1.6271)`, so `δ_s ∈ (1.3729, 1.3730)`;
  `n*(3p) ∈ (2.1171, 2.1172)`, so `δ_p ∈ (0.8828, 0.8829)`. Checked through the squares.
* `pickering_shift`: the He II line n = 8 → 4 and H β (n = 4 → 2) have the same Rydberg factor
  (Z² = 4 cancels the doubled n), so their separation is
  `Δλ = λ(Hβ)(1 − R_H/R_He) ∈ (0.1979, 0.1981)` nm for λ(Hβ) = 486.133 nm,
  `m_α/mₑ = 7294.29954171` (given numbers).
* Experimental axiom: the measured separation, from the air wavelengths 486.13 nm (Hβ) and
  485.93 nm (He II), about 0.20 nm; both wavelengths quoted from memory, the bar ± 0.01 nm is ours.
  `pickering_within_error_bar`: the reduced-mass theory is inside the bar;
  `no_reduced_mass_outside_error_bar`: without the reduced-mass correction (Δλ = 0) it is not.

Not checked: the 6s prediction from the 5s quantum defect (an approximate model estimate).
-/

namespace WikiPhysics.SpectralSeries

open WikiPhysics

theorem ritz_combination (R a b c : ℝ) :
    R * (1 / a ^ 2 - 1 / b ^ 2) + R * (1 / b ^ 2 - 1 / c ^ 2) = R * (1 / a ^ 2 - 1 / c ^ 2) := by
  ring

def Rinf : ℝ := 109737.31568157
def mpme : ℝ := 1836.152673426
def mame : ℝ := 7294.29954171

noncomputable def RH : ℝ := Rinf / (1 + 1 / mpme)

theorem lyman_balmer_ritz :
    RH * (3 / 4) + RH * (5 / 36) = RH * (8 / 9) ∧
    (82258.1 : ℝ) < RH * (3 / 4) ∧ RH * (3 / 4) < 82258.3 ∧
    (15232.9 : ℝ) < RH * (5 / 36) ∧ RH * (5 / 36) < 15233.1 ∧
    (97491.1 : ℝ) < RH * (8 / 9) ∧ RH * (8 / 9) < 97491.3 := by
  refine ⟨by ring, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (unfold RH Rinf mpme; norm_num)

def RNa : ℝ := 109734.697
def limitNa : ℝ := 41449.451

theorem na_3s_defect :
    (1.6270 : ℝ) ^ 2 < RNa / limitNa ∧ RNa / limitNa < (1.6271 : ℝ) ^ 2 ∧
      (3 : ℝ) - 1.6271 = 1.3729 ∧ (3 : ℝ) - 1.6270 = 1.3730 := by
  unfold RNa limitNa; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem na_3p_defect :
    (2.1171 : ℝ) ^ 2 < RNa / (limitNa - 16967.64) ∧
      RNa / (limitNa - 16967.64) < (2.1172 : ℝ) ^ 2 := by
  unfold RNa limitNa; constructor <;> norm_num

/-- Separation H β − He II (8 → 4), nm. -/
noncomputable def pickeringShift : ℝ := 486.133 * (1 - (1 + 1 / mame) / (1 + 1 / mpme))

theorem pickering_shift : (0.1979 : ℝ) < pickeringShift ∧ pickeringShift < 0.1981 := by
  unfold pickeringShift mame mpme; constructor <;> norm_num

/-- Measured separation, nm: 0.20 ± 0.01 (bar ours). -/
def shiftBar : Bar := pm 0.20 0.01
axiom shiftMeas : ℝ
axiom shiftMeas_bar : shiftBar.mem shiftMeas

theorem pickering_within_error_bar : shiftBar.mem pickeringShift := by
  obtain ⟨l, u⟩ := pickering_shift
  show (0.20 - 0.01 : ℝ) ≤ pickeringShift ∧ pickeringShift ≤ 0.20 + 0.01
  constructor <;> norm_num <;> linarith

theorem no_reduced_mass_outside_error_bar : ¬ shiftBar.mem 0 := by
  show ¬ ((0.20 - 0.01 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0.20 + 0.01)
  norm_num

end WikiPhysics.SpectralSeries
