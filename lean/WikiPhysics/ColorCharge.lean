import WikiPhysics.Basic

/-!
# Color charge — מטען צבע

* `epsilon_exchange`: the colour part of a baryon (the determinant of three colour vectors) changes sign under exchange.
* `r_ratio`: 3·ΣQ² = 2, 10/3, 11/3; `anomaly`: 3(2/3 − 1/3) − 1 = 0.
* `casimir_quark`: ¼ Σ λ² = 4/3 for red, green and blue (from the squares of the Gell-Mann matrices, entered as numbers).
* `color_factors`: ½(C − 8/3) = −4/3, 1/6, −2/3, 1/3 for the singlet, octet, antitriplet and sextet.
* `neutral`: the weights of three different colours sum to zero; `string_force`: 0.9 GeV/fm ≈ 1.44e5 N; `beta0`: 33 − 12 = 21.

**Experimental axiom**: the width of the neutral pion, 7.802 ± 0.117 eV (PrimEx-II 2020, published bar, entered from memory).
`three_colors_within_error_bar`: the anomaly formula with N_c = 3, α = 1/137.036, m = 134.977 MeV, f = 92.3 MeV is in the bar.
`one_color_excluded`, `four_colors_excluded`: N_c = 1 and N_c = 4, at fixed quark charges, are not.

**Not checked:** the anomaly formula itself, confinement, the matrices λ as matrices.
-/

namespace WikiPhysics.ColorCharge

noncomputable section

/-- colour singlet of three quarks: the determinant of the colour vectors -/
def singlet (a b c : Fin 3 → ℂ) : ℂ :=
  a 0 * b 1 * c 2 - a 0 * b 2 * c 1 + a 1 * b 2 * c 0 - a 1 * b 0 * c 2 + a 2 * b 0 * c 1 - a 2 * b 1 * c 0

theorem epsilon_exchange (a b c : Fin 3 → ℂ) :
    singlet b a c = -singlet a b c ∧ singlet a c b = -singlet a b c ∧ singlet a a c = 0 := by
  unfold singlet; refine ⟨?_, ?_, ?_⟩ <;> ring

theorem r_ratio : 3 * ((2 / 3 : ℚ) ^ 2 + (1 / 3) ^ 2 + (1 / 3) ^ 2) = 2 ∧
    3 * (2 * (2 / 3 : ℚ) ^ 2 + 2 * (1 / 3) ^ 2) = 10 / 3 ∧ 3 * (2 * (2 / 3 : ℚ) ^ 2 + 3 * (1 / 3) ^ 2) = 11 / 3 := by norm_num

theorem anomaly : (3 : ℚ) * (2 / 3 - 1 / 3) + 0 - 1 = 0 := by norm_num

theorem casimir_quark : (3 + 2 + 0 + 1 / 3 : ℚ) / 4 = 4 / 3 ∧ (3 + 0 + 2 + 1 / 3 : ℚ) / 4 = 4 / 3 ∧
    (0 + 2 + 2 + 4 / 3 : ℚ) / 4 = 4 / 3 := by norm_num

theorem color_factors : (0 - 8 / 3 : ℚ) / 2 = -(4 / 3) ∧ (3 - 8 / 3 : ℚ) / 2 = 1 / 6 ∧ (4 / 3 - 8 / 3 : ℚ) / 2 = -(2 / 3) ∧
    (10 / 3 - 8 / 3 : ℚ) / 2 = 1 / 3 := by norm_num

theorem neutral : (1 / 2 : ℝ) + -(1 / 2) + 0 = 0 ∧
    1 / (2 * Real.sqrt 3) + 1 / (2 * Real.sqrt 3) + -(1 / Real.sqrt 3) = 0 := by
  have h : Real.sqrt 3 ≠ 0 := by positivity
  constructor
  · norm_num
  · have e : 1 / (2 * Real.sqrt 3) = 1 / Real.sqrt 3 / 2 := by
      first | (field_simp; ring) | field_simp
    rw [e]; ring

theorem string_force : |0.9e9 * e / 1e-15 / 1e5 - 1.442| < 0.001 := by
  unfold e; rw [abs_lt]; constructor <;> norm_num

theorem beta0 : (11 : ℤ) * 3 - 2 * 6 = 21 := by norm_num

/-- π⁰ → γγ width in eV for N colours at fixed quark charges -/
def width (N : ℝ) : ℝ := (N / 3) ^ 2 * ((1 / 137.036) ^ 2 * 134.977 ^ 3 / (64 * 92.3 ^ 2) * 1e6) / Real.pi ^ 3

theorem pi_cubed : (31.003 : ℝ) < Real.pi ^ 3 ∧ Real.pi ^ 3 < 31.007 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have a : (3.1415 : ℝ) ^ 3 < Real.pi ^ 3 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have b : Real.pi ^ 3 < (3.1416 : ℝ) ^ 3 := pow_lt_pow_left₀ h2 Real.pi_pos.le (by norm_num)
  constructor
  · refine lt_trans ?_ a; norm_num
  · refine lt_trans b ?_; norm_num

axiom width_pi0 : ℝ
/-- eV; PrimEx-II 2020 -/
axiom width_pi0_bar : (pm 7.802 0.117).mem width_pi0

theorem three_colors_within_error_bar : (pm 7.802 0.117).mem (width 3) := by
  obtain ⟨a, b⟩ := pi_cubed
  have hp : 0 < Real.pi ^ 3 := by positivity
  constructor
  · show (7.802 - 0.117 : ℝ) ≤ width 3
    unfold width; rw [le_div_iff₀ hp]
    refine le_trans (mul_le_mul_of_nonneg_left b.le (by norm_num)) ?_
    norm_num
  · show width 3 ≤ (7.802 + 0.117 : ℝ)
    unfold width; rw [div_le_iff₀ hp]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left a.le (by norm_num))
    norm_num

theorem one_color_excluded : width 1 < width_pi0 := by
  obtain ⟨a, _⟩ := width_pi0_bar
  obtain ⟨p, _⟩ := pi_cubed
  have hp : 0 < Real.pi ^ 3 := by positivity
  have h1 : width 1 < 1 := by
    unfold width; rw [div_lt_one hp]
    refine lt_trans ?_ p; norm_num
  have h2 : (1 : ℝ) < 7.802 - 0.117 := by norm_num
  exact lt_trans h1 (lt_of_lt_of_le h2 a)

theorem four_colors_excluded : width_pi0 < width 4 := by
  obtain ⟨_, b⟩ := width_pi0_bar
  obtain ⟨_, q⟩ := pi_cubed
  have hp : 0 < Real.pi ^ 3 := by positivity
  have h1 : 13 < width 4 := by
    unfold width; rw [lt_div_iff₀ hp]
    refine lt_trans (mul_lt_mul_of_pos_left q (by norm_num)) ?_
    norm_num
  have h2 : (7.802 + 0.117 : ℝ) < 13 := by norm_num
  exact lt_trans (lt_of_le_of_lt b h2) h1

end

end WikiPhysics.ColorCharge
