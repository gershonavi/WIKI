import WikiPhysics.Basic

/-!
# Scintillators — worked numbers

* escape cone of NaI (n = 1.85): sin θ_c = 1/n, fraction per face (1 − cos θ_c)/2 ≈ 7.9 %;
* Birks' law L ∝ dE/dx /(1 + kB dE/dx): electrons vs alphas in plastic;
* Poisson scaling of resolution and timing (LaBr₃ vs NaI, LYSO vs NaI);
* photomultiplier gain δⁿ;
* thermal-neutron capture on ⁶Li: Q-value and the split of energy between α and t;
* neutron capture on hydrogen in organic scintillators: the 2.223 MeV line and the deuteron
  binding energy from the masses, compared with Kessler et al. (1999).
-/

namespace WikiPhysics.Scintillator

/-- NaI escape cone: with cos θ_c = √(1 − 1/n²), n = 1.85, cos θ_c ∈ (0.841, 0.842)
(checked on squares), so the per-face escape fraction (1 − cos θ_c)/2 ∈ (0.0789, 0.0796). -/
theorem escape_cone : (0.841 : ℝ) ^ 2 < 1 - 1 / 1.85 ^ 2 ∧ 1 - 1 / (1.85 : ℝ) ^ 2 < 0.842 ^ 2 ∧
    (0.0789 : ℝ) < (1 - 0.842) / 2 ∧ (1 - 0.841) / 2 < (0.0796 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Birks' law with kB = 0.0126 cm/MeV: an electron (2 MeV/cm) keeps 97.5 % of the light,
an alpha (≈ 900 MeV/cm) only ≈ 8 %. -/
theorem birks : (0.975 : ℝ) < 1 / (1 + 0.0126 * 2) ∧ 1 / (1 + 0.0126 * (2 : ℝ)) < 0.976 ∧
    (0.081 : ℝ) < 1 / (1 + 0.0126 * 900) ∧ 1 / (1 + 0.0126 * (900 : ℝ)) < 0.082 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Poisson: LaBr₃ (63 ph/keV) vs NaI (38): resolution better by √(63/38) ∈ (1.28, 1.29). -/
theorem labr_vs_nai : (1.28 : ℝ) ^ 2 < 63 / 38 ∧ (63 : ℝ) / 38 < 1.29 ^ 2 := by
  constructor <;> norm_num

/-- Timing ∝ √(τ/N): NaI (230 ns, 38/keV) vs LYSO (41 ns, 32/keV): ratio² = (230/38)/(41/32)
∈ (4.72, 4.73), so LYSO times ≈ 2.17× better. -/
theorem timing_ratio : (4.72 : ℝ) < (230 / 38) / (41 / 32) ∧ (230 / 38) / (41 / 32) < (4.73 : ℝ) := by
  constructor <;> norm_num

/-- A 10-dynode PMT with δ = 4: gain 4¹⁰ = 1 048 576. -/
theorem pmt_gain : (4 : ℕ) ^ 10 = 1048576 := by norm_num

/-- ⁶Li(n,α)t with atomic masses (u) and 1 u = 931.49410242 MeV: Q ∈ (4.783, 4.784) MeV. -/
theorem li6_Q : (4.783 : ℝ) < (6.0151228874 + 1.00866491595 - 4.00260325413 - 3.01604928132) * 931.49410242 ∧
    (6.0151228874 + 1.00866491595 - 4.00260325413 - 3.01604928132) * (931.49410242 : ℝ) < 4.784 := by
  constructor <;> norm_num

/-- Momentum balance from rest: E_t/E_α = m_α/m_t, so E_t = Q m_α/(m_α + m_t). -/
theorem two_body_split (Q ma mt : ℝ) (h : ma + mt ≠ 0) :
    Q * ma / (ma + mt) + Q * mt / (ma + mt) = Q := by
  field_simp

/-- Deuteron binding energy from the masses (u → MeV): B ∈ (2.2245660, 2.2245662) MeV. -/
noncomputable def Bmass : ℝ := (1.007276466621 + 1.00866491595 - 2.013553212745) * 931.49410242

theorem Bmass_bounds : (2.2245660 : ℝ) < Bmass ∧ Bmass < 2.2245662 := by
  unfold Bmass; constructor <;> norm_num

/-- The γ-ray carries B − B²/(2M_d c²): 2223.247 keV (recoil 1.319 keV). -/
theorem gamma_line : (2223.246 : ℝ) < 1000 * (2.2245661 - 2.2245661 ^ 2 / (2 * 2.013553212745 * 931.49410242)) ∧
    1000 * ((2.2245661 : ℝ) - 2.2245661 ^ 2 / (2 * 2.013553212745 * 931.49410242)) < 2223.248 := by
  constructor <;> norm_num

/-- Kessler et al. (1999): B = 2.22456614 ± 0.00000041 MeV. -/
axiom Bd : ℝ
axiom Bd_measured : (pm 2.22456614 0.00000041).mem Bd

theorem masses_within_error_bar : (pm 2.22456614 0.00000041).mem Bmass := by
  obtain ⟨h1, h2⟩ := Bmass_bounds
  constructor
  · change (2.22456614 : ℝ) - 0.00000041 ≤ _; linarith
  · change _ ≤ (2.22456614 : ℝ) + 0.00000041; linarith

/-- Reading the 2.223 MeV photopeak as the binding energy (forgetting recoil) is excluded. -/
theorem no_recoil_excluded : ¬ (pm 2.22456614 0.00000041).mem 2.223247 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

end WikiPhysics.Scintillator
