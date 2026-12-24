import WikiPhysics.Basic

/-!
# Antimatter tests of Lorentz and CPT symmetry — antihydrogen 1S–2S and antiproton q/m

* Experimental axiom 1: ALPHA (Nature 557, 71, 2018), 1S–2S transition in trapped antihydrogen,
  f = 2 466 061 103 079.4 ± 5.4 kHz.
* within_error_bar: the hydrogen value expected under the same conditions,
  2 466 061 103 080.3 kHz (± 0.6), lies inside the antihydrogen bar, as CPT symmetry requires.
  Exclusion: a CPT-violating fractional shift of 10⁻¹¹ (≈ 24.7 kHz) is excluded.
* Experimental axiom 2: BASE (Nature 601, 53, 2022), charge-to-mass ratio of antiproton to proton,
  R = 1.000000000003 ± 0.000000000016.
  within_error_bar: R = 1 is inside; a difference of 10⁻¹⁰ is excluded.
* Arithmetic: relative precision 5.4/2.466 × 10⁻⁹ ≈ 2.2 × 10⁻¹²; the H⁻ ion used in place of the
  proton has m(H⁻)/m_p ≈ 1 + 2m_e/m_p; Dehmelt's 0.2 Hz at 185 MHz corresponds to
  h·0.2 Hz ≈ 8.3 × 10⁻¹⁶ eV ≈ 10⁻²⁴ GeV.
-/

namespace WikiPhysics.AntimatterLorentzTests

/-- kHz offsets from 2 466 061 103 000 kHz. -/
def alpha1S2S : Bar := ⟨79.4 - 5.4, 79.4 + 5.4⟩

axiom fAntiH : ℝ
axiom fAntiH_measured : alpha1S2S.mem fAntiH

theorem within_error_bar : alpha1S2S.mem 80.3 := by
  constructor <;> norm_num [alpha1S2S]

/-- 10⁻¹¹ of 2.466 × 10¹² kHz is 24.66 kHz; 80.3 + 24.66 lies outside. -/
theorem cpt_shift_excluded : ¬ alpha1S2S.mem (80.3 + 1e-11 * 2466061103080.3) := by
  rintro ⟨_, h⟩
  have h' : (80.3 + 1e-11 * 2466061103080.3 : ℝ) ≤ 79.4 + 5.4 := h
  norm_num at h'

theorem relative_precision : (5.4 : ℝ) / 2466061103079.4 < 2.2e-12 + 1e-14 := by norm_num

def baseQm : Bar := ⟨1.000000000003 - 0.000000000016, 1.000000000003 + 0.000000000016⟩

axiom ratioQm : ℝ
axiom ratioQm_measured : baseQm.mem ratioQm

theorem qm_within_error_bar : baseQm.mem 1 := by
  constructor <;> norm_num [baseQm]

theorem qm_difference_excluded : ¬ baseQm.mem (1 + 1e-10) := by
  rintro ⟨_, h⟩
  have h' : (1 + 1e-10 : ℝ) ≤ 1.000000000003 + 0.000000000016 := h
  norm_num at h'

/-- H⁻ is heavier than the proton by about two electron masses: 1 + 2/1836.15 ∈ [1.001089, 1.001090]. -/
theorem hminus_mass_ratio : (1.001089 : ℝ) ≤ 1 + 2 / 1836.15 ∧ 1 + 2 / 1836.15 ≤ (1.001090 : ℝ) := by
  constructor <;> norm_num

/-- h × 0.2 Hz in eV: 6.62607015e-34 × 0.2 / 1.602176634e-19 ∈ [8.2, 8.3] × 10⁻¹⁶ eV. -/
theorem dehmelt_energy :
    (8.2e-16 : ℝ) ≤ 6.62607015e-34 * 0.2 / 1.602176634e-19 ∧
    6.62607015e-34 * 0.2 / 1.602176634e-19 ≤ (8.3e-16 : ℝ) := by
  constructor <;> norm_num

end WikiPhysics.AntimatterLorentzTests
