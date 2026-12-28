import WikiPhysics.Basic

/-!
# Jets (סילון (פיזיקת חלקיקים))

**Experimental axiom:** angular distribution `1 + α cos²θ` of the jet axis in e⁺e⁻ at 7.4 GeV, `α = 0.97 ± 0.14`
(SLAC–LBL, 1975, quoted in the review of Ali and Kramer, arXiv:1012.2288; published error).
* `spin_half_within_error_bar`: `α = 1` (spin ½) lies inside; `spin_zero_excluded`: `α = −1` lies outside;
* `sigma_distance`: the spin-0 value is more than 14 bars away.

Checked definitions and examples: the kT-family distances for the three-particle example (`antikt_step1`, `antikt_step2`,
`kt_first`), thrust of the three-jet star (`thrust_star` for the axis along a jet), the invariant mass of two massless
jets (`dijet_mass`) and the back-to-back number, opening angles, `C_A/C_F`.

Not checked: that the chosen axis maximises the thrust, the emission probability, hadronisation, infrared safety as a general
theorem, and the figure.
-/

namespace WikiPhysics.ParticleJets

open WikiPhysics

noncomputable section

axiom alphaJ : ℝ
axiom alphaJ_measured : (pm 0.97 0.14).mem alphaJ

theorem spin_half_within_error_bar : (pm 0.97 0.14).mem 1 := by
  constructor
  · show (0.97 : ℝ) - 0.14 ≤ 1
    norm_num
  · show (1 : ℝ) ≤ 0.97 + 0.14
    norm_num

theorem spin_zero_excluded : (-1 : ℝ) < alphaJ := by
  have h : (0.97 : ℝ) - 0.14 ≤ alphaJ := alphaJ_measured.1
  linarith

theorem sigma_distance : (14 : ℝ) < (0.97 - (-1)) / 0.14 := by norm_num

/-- `min(p₁^2k, p₂^2k) (Δ/R)²` for k = −1 -/
def dAnti (p q D R : ℝ) : ℝ := min (1 / p ^ 2) (1 / q ^ 2) * (D / R) ^ 2
/-- the same for k = 1 -/
def dKt (p q D R : ℝ) : ℝ := min (p ^ 2) (q ^ 2) * (D / R) ^ 2

lemma dAB : dAnti 100 20 0.3 0.5 = 3.6e-5 := by
  unfold dAnti
  rw [min_eq_left (by norm_num)]; norm_num
lemma dAC : dAnti 100 1 0.5 0.5 = 1e-4 := by
  unfold dAnti
  rw [min_eq_left (by norm_num)]; norm_num
lemma dBC : dAnti 20 1 0.2 0.5 = 4e-4 := by
  unfold dAnti
  rw [min_eq_left (by norm_num)]; norm_num

theorem antikt_step1 : dAnti 100 20 0.3 0.5 < dAnti 100 1 0.5 0.5 ∧
    dAnti 100 20 0.3 0.5 < dAnti 20 1 0.2 0.5 ∧ dAnti 100 20 0.3 0.5 < 1 / (100 : ℝ) ^ 2 := by
  rw [dAB, dAC, dBC]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- pT-weighted position of the merged pair, and the second merging -/
theorem antikt_step2 : (100 * 0 + 20 * 0.3) / (120 : ℝ) = 0.05 ∧ dAnti 120 1 0.45 0.5 < 1 / (120 : ℝ) ^ 2 := by
  constructor
  · norm_num
  · unfold dAnti
    rw [min_eq_left (by norm_num)]; norm_num

theorem kt_first : dKt 20 1 0.2 0.5 < dKt 100 1 0.5 0.5 ∧ dKt 20 1 0.2 0.5 < dKt 100 20 0.3 0.5 := by
  unfold dKt
  constructor
  · rw [min_eq_right (by norm_num), min_eq_right (by norm_num)]; norm_num
  · rw [min_eq_right (by norm_num), min_eq_right (by norm_num)]; norm_num

theorem thrust_star : (|(1 : ℝ)| + |-(1 / 2 : ℝ)| + |-(1 / 2 : ℝ)|) / 3 = 2 / 3 := by
  rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  norm_num

/-- `m² = (E₁+E₂)² − |p₁+p₂|²` with `E = p cosh y`, `p_z = p sinh y`, the second jet at angle `φ` -/
theorem dijet_mass (p q y z phi : ℝ) :
    (p * Real.cosh y + q * Real.cosh z) ^ 2 - (p + q * Real.cos phi) ^ 2 - (q * Real.sin phi) ^ 2
      - (p * Real.sinh y + q * Real.sinh z) ^ 2 = 2 * p * q * (Real.cosh (y - z) - Real.cos phi) := by
  have h1 := Real.cosh_sq y
  have h2 := Real.cosh_sq z
  have h3 := Real.sin_sq_add_cos_sq phi
  rw [Real.cosh_sub]
  linear_combination p ^ 2 * h1 + q ^ 2 * h2 - q ^ 2 * h3

theorem back_to_back : 2 * 50 * 50 * (Real.cosh 0 - Real.cos Real.pi) = (100 : ℝ) ^ 2 := by
  rw [Real.cosh_zero, Real.cos_pi]; norm_num

theorem w_angles : (2 * 80 / 200 : ℝ) = 0.8 ∧ (2 * 80 / 500 : ℝ) = 0.32 ∧ (3 / (4 / 3) : ℝ) = 2.25 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

end

end WikiPhysics.ParticleJets
