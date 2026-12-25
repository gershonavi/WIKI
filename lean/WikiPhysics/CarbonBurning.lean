import WikiPhysics.Basic

/-!
# Carbon-burning process (תהליך שריפת הפחמן)

**No experimental axiom.** The Q-values are computed from the AME2020 atomic masses
(central values, rounded to 10⁻⁸ u) and `1 u = 931.49410242 MeV/c²` (CODATA), which are
used here as exact inputs; their uncertainties (≲ 10⁻⁸ u, i.e. ≲ 10 eV in Q) are far below
the rounding of the bounds proved. Stellar-model numbers in the article (temperatures,
durations) are quoted, not derived.

Checks:
* Q-values of the five exit channels of `¹²C + ¹²C`: `²⁰Ne+α ∈ (4.616, 4.618)`,
  `²³Na+p ∈ (2.240, 2.242)`, `²³Mg+n ∈ (−2.599, −2.597)`, `²⁴Mg+γ ∈ (13.933, 13.934)`,
  `¹⁶O+2α ∈ (−0.114, −0.112)` MeV;
* Gamow peak at `T = 6×10⁸ K` (`kT = 51.704 keV`, `E_G = 7613.7 MeV`):
  `E₀³ = E_G (kT)²/4` puts `E₀` between 1.71 and 1.73 MeV;
* the effective temperature exponent `ν = (3E₀/kT − 2)/3 ∈ (32.5, 32.7)`, and
  `1.1³² > 21`: a 10 % rise in temperature multiplies the rate by more than 21;
* energy yield per kilogram of carbon vs hydrogen: ratio in (46, 47).
-/

namespace WikiPhysics.CarbonBurning

noncomputable def u : ℝ := 931.49410242
noncomputable def mC : ℝ := 12
noncomputable def mNe20 : ℝ := 19.99244018
noncomputable def mHe4 : ℝ := 4.00260325
noncomputable def mNa23 : ℝ := 22.98976928
noncomputable def mH1 : ℝ := 1.00782503
noncomputable def mMg23 : ℝ := 22.99412410
noncomputable def mn : ℝ := 1.00866492
noncomputable def mMg24 : ℝ := 23.98504170
noncomputable def mO16 : ℝ := 15.99491462

theorem q_neon : (4.616:ℝ) < (2 * mC - mNe20 - mHe4) * u ∧ (2 * mC - mNe20 - mHe4) * u < 4.618 := by
  simp only [mC, mNe20, mHe4, u]; constructor <;> norm_num

theorem q_sodium : (2.240:ℝ) < (2 * mC - mNa23 - mH1) * u ∧ (2 * mC - mNa23 - mH1) * u < 2.242 := by
  simp only [mC, mNa23, mH1, u]; constructor <;> norm_num

theorem q_mg23 : (-2.599:ℝ) < (2 * mC - mMg23 - mn) * u ∧ (2 * mC - mMg23 - mn) * u < -2.597 := by
  simp only [mC, mMg23, mn, u]; constructor <;> norm_num

theorem q_mg24 : (13.933:ℝ) < (2 * mC - mMg24) * u ∧ (2 * mC - mMg24) * u < 13.934 := by
  simp only [mC, mMg24, u]; constructor <;> norm_num

theorem q_oxygen : (-0.114:ℝ) < (2 * mC - mO16 - 2 * mHe4) * u ∧ (2 * mC - mO16 - 2 * mHe4) * u < -0.112 := by
  simp only [mC, mO16, mHe4, u]; constructor <;> norm_num

/-- Gamow peak: `E₀³ = E_G (kT)²/4` with `E₀ ∈ (1.71, 1.73)` MeV. -/
theorem gamow_peak : (1.71:ℝ) ^ 3 < 7613.7 * 0.051704 ^ 2 / 4 ∧ 7613.7 * (0.051704:ℝ) ^ 2 / 4 < 1.73 ^ 3 := by
  constructor <;> norm_num

theorem temperature_exponent :
    (32.5:ℝ) < (3 * 1.72 / 0.051704 - 2) / 3 ∧ (3 * (1.72:ℝ) / 0.051704 - 2) / 3 < 32.7 := by
  constructor <;> norm_num

theorem ten_percent_hotter : (21:ℝ) < 1.1 ^ 32 := by norm_num

/-- Energy per kg: hydrogen (26.731 MeV per 4 H atoms) vs carbon (3.429 MeV per two ¹²C). -/
theorem yield_ratio :
    (46:ℝ) < (26.731 / (4 * 1.00782503)) / (3.429 / 24) ∧
      (26.731 / (4 * 1.00782503)) / (3.429 / 24) < (47:ℝ) := by
  constructor <;> norm_num

end WikiPhysics.CarbonBurning
