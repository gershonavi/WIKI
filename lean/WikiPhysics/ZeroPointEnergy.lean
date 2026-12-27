import WikiPhysics.Basic

/-!
# Zero-point energy — אנרגיית נקודת האפס

* `lower_bound`: ħ²/(8mX) + mω²X/2 ≥ ħω/2 for every X = Δx² > 0; `attained` at X = ħ/(2mω).
* `gaussian_ground_state`: the coefficient identity behind Hψ₀ = (ħω/2)ψ₀.
* `debye_zero_point`: ∫₀^ωD (9N/ωD³)ω²·ħω/2 dω = (9/8)Nħω_D.
* `cutoff_sum`: Σ n xⁿ = x/(1 − x)²; `casimir_number`: 1.300e-3 Pa at 1 µm from π²ħc/(240 a⁴) = πhc/(480 a⁴).

**Experimental axioms**: the dissociation energies of H₂ and D₂, 36118.0696 ± 0.0004 and 36748.3629 ± 0.0007 cm⁻¹ (published
laser-spectroscopy values, Liu et al. 2009 and 2010, entered from memory and slightly rounded).
`isotope_shift`: the difference of zero-point energies computed from ω_e, ω_e x_e of H₂ and the ratio of reduced masses is within
2 cm⁻¹ of the measured difference; the bar 2 cm⁻¹ is OURS and covers the neglected higher terms (the prediction is not inside
the much smaller experimental bar). `no_zero_point_excluded`: a zero difference is excluded.

**Not checked:** the uncertainty relation itself, the limit ε → 0 of the regularised sum, the helium numbers, the cosmological estimate.
-/

namespace WikiPhysics.ZeroPointEnergy

noncomputable section

theorem lower_bound (hb m w X : ℝ) (hm : 0 < m) (hX : 0 < X) :
    hb * w / 2 ≤ hb ^ 2 / (8 * m * X) + m * w ^ 2 * X / 2 := by
  have key : hb ^ 2 / (8 * m * X) + m * w ^ 2 * X / 2 - hb * w / 2 = (hb - 2 * m * w * X) ^ 2 / (8 * m * X) := by
    first | (field_simp; ring) | field_simp
  have : 0 ≤ (hb - 2 * m * w * X) ^ 2 / (8 * m * X) := by positivity
  linarith

theorem attained (hb m w : ℝ) (hm : 0 < m) (hw : 0 < w) (hh : 0 < hb) :
    hb ^ 2 / (8 * m * (hb / (2 * m * w))) + m * w ^ 2 * (hb / (2 * m * w)) / 2 = hb * w / 2 := by
  have h1 : hb ^ 2 / (8 * m * (hb / (2 * m * w))) = hb * w / 4 := by
    rw [div_eq_iff (by positivity)]
    first | (field_simp; ring) | field_simp
  have h2 : m * w ^ 2 * (hb / (2 * m * w)) / 2 = hb * w / 4 := by
    first | (field_simp; ring) | field_simp
  rw [h1, h2]; ring

theorem gaussian_ground_state (hb m w x : ℝ) (hm : m ≠ 0) (hh : hb ≠ 0) :
    -(hb ^ 2 / (2 * m)) * ((m * w / hb) ^ 2 * x ^ 2 - m * w / hb) + m * w ^ 2 * x ^ 2 / 2 = hb * w / 2 := by
  first | (field_simp; ring) | field_simp

theorem debye_zero_point (N hb D : ℝ) (hD : D ≠ 0) :
    ∫ w in (0 : ℝ)..D, (9 * N / D ^ 3 * hb / 2) * w ^ 3 = 9 / 8 * N * hb * D := by
  rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  first | (field_simp; ring) | field_simp

theorem cutoff_sum (x : ℝ) (hx : ‖x‖ < 1) : ∑' n : ℕ, (n : ℝ) * x ^ n = x / (1 - x) ^ 2 :=
  tsum_coe_mul_geometric_of_norm_lt_one hx

theorem casimir_number : |Real.pi * h * c / 480 * 1e24 - 1.300e-3| < 1e-6 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have e1 : Real.pi * h * c / 480 * 1e24 = Real.pi * (h * c / 480 * 1e24) := by ring
  have b1 : (4.1384e-4 : ℝ) < h * c / 480 * 1e24 := by unfold h c; norm_num
  have b2 : h * c / 480 * 1e24 < (4.1385e-4 : ℝ) := by unfold h c; norm_num
  rw [e1, abs_lt]
  constructor <;> nlinarith

/-- zero-point energy of the anharmonic oscillator, cm⁻¹ -/
def G0 (w wx : ℝ) : ℝ := w / 2 - wx / 4

/-- square of the ratio of vibration frequencies D₂/H₂ = m_p/m_d (nuclear masses in u) -/
def ratio2 : ℝ := 1.007276467 / 2.013553213

axiom D0_H2 : ℝ
/-- cm⁻¹ -/
axiom D0_H2_bar : (pm 36118.0696 0.0004).mem D0_H2
axiom D0_D2 : ℝ
/-- cm⁻¹ -/
axiom D0_D2_bar : (pm 36748.3629 0.0007).mem D0_D2

theorem G0_H2 : G0 4401.21 121.33 = 2170.2725 := by unfold G0; norm_num

theorem sqrt_ratio : (0.70728 : ℝ) < Real.sqrt ratio2 ∧ Real.sqrt ratio2 < 0.70729 := by
  unfold ratio2
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem isotope_shift :
    |(G0 4401.21 121.33 - G0 (4401.21 * Real.sqrt ratio2) (121.33 * ratio2)) - (D0_D2 - D0_H2)| < 2 := by
  obtain ⟨a1, a2⟩ := D0_H2_bar
  obtain ⟨b1, b2⟩ := D0_D2_bar
  simp only [pm] at a1 a2 b1 b2
  obtain ⟨s1, s2⟩ := sqrt_ratio
  have r1 : (0.50024 : ℝ) < ratio2 := by unfold ratio2; norm_num
  have r2 : ratio2 < (0.50026 : ℝ) := by unfold ratio2; norm_num
  unfold G0
  rw [abs_lt]; constructor <;> linarith

theorem no_zero_point_excluded : 600 < D0_D2 - D0_H2 := by
  obtain ⟨a1, a2⟩ := D0_H2_bar
  obtain ⟨b1, b2⟩ := D0_D2_bar
  simp only [pm] at a1 a2 b1 b2
  linarith

end

end WikiPhysics.ZeroPointEnergy
