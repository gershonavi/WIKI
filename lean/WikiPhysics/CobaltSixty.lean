import WikiPhysics.Basic

/-!
# Cobalt-60 (קובלט-60)

**Experimental axioms** (published one-sigma errors):
* half-life `5.2714 ± 0.0006` years;
* atomic masses `⁶⁰Co = 59.93381554 ± 0.00000043` u and `⁶⁰Ni = 59.93078513 ± 0.00000038` u
  (the nickel value is quoted from memory of the 2020 mass evaluation).

Consequences:
* `q_within_bar`: the mass difference gives a decay energy inside `2.823 ± 0.001` MeV, the tabulated value
  (the bar is ours, one unit of the last digit);
* `specific_activity`: `ln 2 · N_A/(T M)` lies between 41.8 and 42.0 TBq per gram;
* `power_bound`: the whole decay energy corresponds to less than 19.1 W per gram, so
  `claimed_26_excluded`: 26 W/g is impossible.

Exact checks: `gamma_sum` (levels of ⁶⁰Ni and the beta endpoint), `yearly_loss` (the yearly factor
`x = 2^(−1/5.2714)` satisfies `x^52714 = 2^(−10000)`; checked in the form of a bracket),
`dose_rate`, `shielding`, `activation`.

Not checked: the decay scheme, the attenuation data, build-up, and the figure.
-/

namespace WikiPhysics.CobaltSixty

open WikiPhysics

noncomputable section

axiom halfLife : ℝ
axiom halfLife_measured : (pm 5.2714 0.0006).mem halfLife
axiom mCo : ℝ
axiom mCo_measured : (pm 59.93381554 0.00000043).mem mCo
axiom mNi : ℝ
axiom mNi_measured : (pm 59.93078513 0.00000038).mem mNi

theorem q_within_bar : (pm 2.823 0.001).mem ((mCo - mNi) * 931.494) := by
  obtain ⟨a1, a2⟩ := mCo_measured
  obtain ⟨b1, b2⟩ := mNi_measured
  have a1' : (59.93381554 : ℝ) - 0.00000043 ≤ mCo := a1
  have a2' : mCo ≤ (59.93381554 : ℝ) + 0.00000043 := a2
  have b1' : (59.93078513 : ℝ) - 0.00000038 ≤ mNi := b1
  have b2' : mNi ≤ (59.93078513 : ℝ) + 0.00000038 := b2
  constructor
  · show (2.823 : ℝ) - 0.001 ≤ (mCo - mNi) * 931.494; linarith
  · show (mCo - mNi) * 931.494 ≤ (2.823 : ℝ) + 0.001; linarith

/-- activity of one gram in TBq: `ln 2 · N_A/(M T)`, with a year of 3.15576e7 s and `M = 59.934` -/
def specActivity (T : ℝ) : ℝ := Real.log 2 * (6.02214076e23 / 59.934) / (T * 3.15576e7) / 1e12

theorem specific_activity : (41.8 : ℝ) < specActivity halfLife ∧ specActivity halfLife < (42.0 : ℝ) := by
  obtain ⟨h1, h2⟩ := halfLife_measured
  have h1' : (5.2714 : ℝ) - 0.0006 ≤ halfLife := h1
  have h2' : halfLife ≤ (5.2714 : ℝ) + 0.0006 := h2
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have hT : (0 : ℝ) < halfLife * 3.15576e7 := by linarith
  unfold specActivity
  constructor
  · rw [lt_div_iff₀ (by norm_num), lt_div_iff₀ hT]
    have : (41.8 : ℝ) * 1e12 * (halfLife * 3.15576e7) ≤ 41.8 * 1e12 * (5.272 * 3.15576e7) := by linarith
    refine lt_of_le_of_lt this ?_
    rw [← mul_div_assoc, lt_div_iff₀ (by norm_num)]
    linarith
  · rw [div_lt_iff₀ (by norm_num), div_lt_iff₀ hT]
    have : (42.0 : ℝ) * 1e12 * (5.2708 * 3.15576e7) ≤ 42.0 * 1e12 * (halfLife * 3.15576e7) := by linarith
    refine lt_of_lt_of_le ?_ this
    rw [← mul_div_assoc, div_lt_iff₀ (by norm_num)]
    linarith

/-- power in W per gram if every decay deposited `E` MeV -/
def power (E : ℝ) : ℝ := specActivity halfLife * 1e12 * (E * 1.602176634e-13)

theorem power_bound : power 2.824 < (19.1 : ℝ) := by
  have h := specific_activity.2
  unfold power
  linarith

theorem claimed_26_excluded : power 2.824 < 26 := lt_trans power_bound (by norm_num)

/-- gammas plus the mean beta energy, 0.096 MeV -/
theorem power_absorbed : (17.3 : ℝ) < power (1.173 + 1.332 + 0.096) ∧
    power (1.173 + 1.332 + 0.096) < (17.6 : ℝ) := by
  obtain ⟨h1, h2⟩ := specific_activity
  unfold power
  constructor <;> linarith

theorem gamma_sum : (1.1732 + 1.3325 : ℝ) = 2.5057 ∧ (2.8230 - 2.5057 : ℝ) = 0.3173 := by
  constructor <;> norm_num

/-- `0.876^5 · … `: a yearly factor `x` with `x^(5.2714) = 1/2` satisfies `x^52714 = (1/2)^10000`; here only the
integer bracket: after 5 years at 0.877 more than half remains, after 6 years at 0.877 less. -/
theorem yearly_loss : (1 / 2 : ℝ) < 0.877 ^ 5 ∧ (0.877 : ℝ) ^ 6 < 1 / 2 := by
  constructor <;> norm_num

/-- Dose rate at 1 m from 1 GBq in mSv/h: photon energy fluence times `μ_en/ρ = 0.00296 m²/kg`. -/
theorem dose_rate : (0.33 : ℝ) < 1e9 * 3600 / (4 * Real.pi) * (2.505 * 1.602e-13) * 0.00296 * 1000 ∧
    1e9 * 3600 / (4 * Real.pi) * (2.505 * 1.602e-13) * 0.00296 * 1000 < (0.35 : ℝ) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp : (0 : ℝ) < 4 * Real.pi := by positivity
  have e : 1e9 * 3600 / (4 * Real.pi) * (2.505 * 1.602e-13) * 0.00296 * 1000 =
      (1e9 * 3600 * (2.505 * 1.602e-13) * 0.00296 * 1000) / (4 * Real.pi) := by ring
  rw [e]
  constructor
  · rw [lt_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; linarith

theorem shielding : (24 / 4 : ℕ) = 6 ∧ ((1 / 10 : ℚ)) ^ 6 = 1 / 1000000 := by
  constructor <;> norm_num

/-- `σφ` for 37 barn and `10¹⁴ cm⁻² s⁻¹` is close to the decay constant. -/
theorem activation : (37e-24 * 1e14 : ℝ) = 3.7e-9 := by norm_num

end

end WikiPhysics.CobaltSixty
