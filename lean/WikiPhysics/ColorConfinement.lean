import WikiPhysics.Basic

/-!
# Color confinement (כליאת צבע)

Checks of the worked examples of the article.

* Colour factor of the one-gluon exchange between a quark and an antiquark in a singlet:
  `C_F = (N² − 1)/(2N) = 4/3` for `N = 3`.
* Dimension counts of the SU(3) products: `3 ⊗ 3̄ = 1 ⊕ 8` (9 = 1 + 8), `3 ⊗ 3 = 3̄ ⊕ 6`
  (9 = 3 + 6) and `3 ⊗ 3 ⊗ 3 = 1 ⊕ 8 ⊕ 8 ⊕ 10` (27 = 1 + 8 + 8 + 10).
* String tension `σ ≈ 0.18 GeV²` in GeV/fm (`ħc = 0.1973 GeV fm`): between 0.912 and 0.913;
  a tension of `0.9 GeV/fm` in newtons: between `1.44 × 10⁵` and `1.45 × 10⁵` N.
* Rotating string with light-speed ends: from `E = πσR` and `J = πσR²/2` follows
  `J = E²/(2πσ)`, i.e. the Regge slope `α' = 1/(2πσ)`.
* Deconfinement temperature `156.5 MeV` in kelvin: between `1.81 × 10¹²` and `1.82 × 10¹²` K.

**Experimental axioms**: the masses of ρ(770) and ρ₃(1690), `775.26 ± 0.23 MeV` and
`1688.8 ± 2.1 MeV` (PDG averages, quoted from memory; the bars are the PDG ones as we recall
them). From them the measured Regge slope `(3 − 1)/(M₃² − M₁²)` lies between 0.885 and
0.892 GeV⁻² (`slope_within_error_bar`). The string model with our rounded input
`σ = 0.18 GeV²` (not a measured value in this file) gives `1/(2πσ) ≈ 0.884 GeV⁻²`; we
prove only that it is within 1 % of the measured slope, not inside its bar.
-/

namespace WikiPhysics.ColorConfinement

open WikiPhysics Real

/-- Quadratic Casimir of the fundamental representation of SU(N). -/
noncomputable def CF (N : ℝ) : ℝ := (N ^ 2 - 1) / (2 * N)

theorem CF_three : CF 3 = 4 / 3 := by unfold CF; norm_num

theorem dims : 3 * 3 = 1 + 8 ∧ 3 * 3 = 3 + 6 ∧ 3 * 3 * 3 = 1 + 8 + 8 + 10 := by decide

theorem sigma_GeV_per_fm : 0.912 < (0.18 : ℝ) / 0.1973 ∧ (0.18 : ℝ) / 0.1973 < 0.913 := by
  constructor <;> norm_num

/-- `0.9 GeV/fm` in newtons. -/
noncomputable def tensionN : ℝ := 0.9 * 1e9 * e / 1e-15

theorem tensionN_bounds : 1.44e5 < tensionN ∧ tensionN < 1.45e5 := by
  unfold tensionN e; constructor <;> norm_num

/-- Rotating string: `J = E²/(2πσ)`. -/
theorem regge_relation (σ R : ℝ) (hσ : σ ≠ 0) :
    (π * σ * R) ^ 2 / (2 * π * σ) = π * σ * R ^ 2 / 2 := by
  have hp : π ≠ 0 := pi_ne_zero
  first | (field_simp; ring) | field_simp

/-- `156.5 MeV / k_B` in kelvin. -/
noncomputable def TcK : ℝ := 156.5e6 * e / kB

theorem TcK_bounds : 1.81e12 < TcK ∧ TcK < 1.82e12 := by
  unfold TcK e kB; constructor <;> norm_num

/-! ## Regge slope of the ρ trajectory -/

/-- ρ(770) mass, GeV. -/
axiom mRho : ℝ
axiom mRho_bar : (pm 0.77526 0.00023).mem mRho
/-- ρ₃(1690) mass, GeV. -/
axiom mRho3 : ℝ
axiom mRho3_bar : (pm 1.6888 0.0021).mem mRho3

/-- Measured slope from the J = 1 and J = 3 members. -/
noncomputable def slope : ℝ := 2 / (mRho3 ^ 2 - mRho ^ 2)

theorem diff_bounds : 2.2435 < mRho3 ^ 2 - mRho ^ 2 ∧ mRho3 ^ 2 - mRho ^ 2 < 2.2585 := by
  obtain ⟨a1, a2⟩ := mRho_bar
  obtain ⟨b1, b2⟩ := mRho3_bar
  norm_num at a1 a2 b1 b2
  constructor <;> nlinarith

theorem slope_within_error_bar : 0.885 < slope ∧ slope < 0.892 := by
  obtain ⟨d1, d2⟩ := diff_bounds
  unfold slope
  constructor
  · rw [lt_div_iff₀ (by linarith)]; nlinarith
  · rw [div_lt_iff₀ (by linarith)]; nlinarith

/-- String-model slope with `σ = 0.18 GeV²`. -/
noncomputable def stringSlope : ℝ := 1 / (2 * π * 0.18)

theorem stringSlope_bounds : 0.8841 < stringSlope ∧ stringSlope < 0.8843 := by
  have p1 := pi_gt_d4
  have p2 := pi_lt_d4
  unfold stringSlope
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

theorem string_slope_within_one_percent : |stringSlope - slope| < 0.01 * slope := by
  obtain ⟨s1, s2⟩ := slope_within_error_bar
  obtain ⟨t1, t2⟩ := stringSlope_bounds
  rw [abs_lt]; constructor <;> linarith

end WikiPhysics.ColorConfinement
