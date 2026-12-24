import WikiPhysics.Basic

/-!
# Balmer series — H-β from the Rydberg formula

Theory: 1/λ_vac = R_H (1/4 − 1/m²) with R_H = R∞/(1 + mₑ/mₚ) (reduced mass); for m = 4
λ_vac = 16/(3 R_H). The air wavelength is λ_air = λ_vac / n_air with n_air = 1.000279 at 486 nm
(standard dry air, Edlén formula), taken as given. R∞ and mₑ/mₚ are CODATA values, taken as given.

* Experimental axiom: the H-β air wavelength 486.135 nm, with *our* bar ± 0.010 nm. The bar is
  wider than the measurement error on purpose: the Bohr–Rydberg formula ignores fine structure
  and the Lamb shift, which move the line by a few picometres.
* `hbeta_within`: the theory value (≈ 486.138 nm) lies in the bar.
* `infinite_mass_excluded`: using R∞ instead of R_H (no reduced-mass correction) gives ≈ 485.873 nm,
  excluded.
* `vacuum_excluded`: forgetting the air refractive index gives ≈ 486.274 nm, excluded.
* `balmer_B`: 4/R∞ ≈ 364.5068 nm, the constant B quoted in the article (it belongs to R∞, i.e. to
  an infinitely heavy nucleus in vacuum, not to Balmer's air measurements).
-/

namespace WikiPhysics.BalmerSeries

def Rinf : ℝ := 10973731.568160
def meOverMp : ℝ := 5.446170214e-4
def nAir : ℝ := 1.000279

noncomputable def RH : ℝ := Rinf / (1 + meOverMp)

/-- Air wavelength of H-β in nm. -/
noncomputable def lamBetaAir : ℝ := 16 / (3 * RH * nAir) * 1e9
noncomputable def lamBetaInfMass : ℝ := 16 / (3 * Rinf * nAir) * 1e9
noncomputable def lamBetaVac : ℝ := 16 / (3 * RH) * 1e9

def barBeta : Bar := ⟨486.135 - 0.010, 486.135 + 0.010⟩
axiom lamBeta : ℝ
axiom lamBeta_measured : barBeta.mem lamBeta

theorem hbeta_within : barBeta.mem lamBetaAir := by
  unfold Bar.mem lamBetaAir RH Rinf meOverMp nAir barBeta
  constructor <;> norm_num

theorem infinite_mass_excluded : ¬ barBeta.mem lamBetaInfMass := by
  unfold Bar.mem lamBetaInfMass Rinf nAir barBeta
  rintro ⟨h1, -⟩; norm_num at h1

theorem vacuum_excluded : ¬ barBeta.mem lamBetaVac := by
  unfold Bar.mem lamBetaVac RH Rinf meOverMp barBeta
  rintro ⟨-, h2⟩; norm_num at h2

theorem balmer_B : (364.5068 : ℝ) < 4 / Rinf * 1e9 ∧ 4 / Rinf * 1e9 < 364.5069 := by
  unfold Rinf; constructor <;> norm_num

end WikiPhysics.BalmerSeries
