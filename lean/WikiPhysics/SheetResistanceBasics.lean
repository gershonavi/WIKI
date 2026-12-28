import WikiPhysics.Basic

/-!
# Sheet resistance (התנגדות משטחית)

**Experimental axiom:** the fraction of white light removed by one layer of graphene, `2.3 ± 0.1 %`
(Nair et al., Science 320, 1308, 2008; published).
* `graphene_within_error_bar`: a film of sheet resistance `4ħ/e²` (16.43 kΩ) removes `1 − 1/(1 + πα/2)²`, about 2.25 %,
  inside the bar. The value `4ħ/e²` is quoted from the theory of graphene, not derived;
* `bilayer_excluded`: two layers would remove more than 4 %, outside the bar.

Derivations: `squares` (resistance of a strip), `film_balance` (transmitted + reflected + absorbed = 1),
`max_absorption` (at most one half), `probe_factor` (four probes in line: the logarithms give `2 ln 2`),
`van_der_pauw_symmetric`, `drude`.
Numbers: 4.532, copper foil, graphene and implanted silicon, the van der Pauw example.

Not checked: the potential of a point contact as a solution of Laplace's equation, and the figure.
* `van_der_pauw_line`: for four contacts on the edge of a half plane the two exponentials add to 1 (the conformal map itself is not checked). `layers_in_parallel`, `contact_line`, `finger_loss`, `drude_quantum`: derivations and worked numbers.
-/

namespace WikiPhysics.SheetResistanceBasics

open WikiPhysics

noncomputable section

axiom opacity : ℝ
/-- per cent -/
axiom opacity_measured : (pm 2.3 0.1).mem opacity

/-- `q = Z₀/(2 R_s)`; for `R_s = 4ħ/e²` this is `πα/2` -/
def q1 : ℝ := Real.pi / 137.035999 / 2
def removed (q : ℝ) : ℝ := 100 * (1 - 1 / (1 + q) ^ 2)

lemma q1_bounds : (0.01146 : ℝ) < q1 ∧ q1 < (0.01147 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have e : q1 = Real.pi / 274.071998 := by unfold q1; rw [div_div]; norm_num
  rw [e]
  constructor
  · rw [lt_div_iff₀ (by norm_num)]
    refine lt_trans ?_ p1
    norm_num
  · rw [div_lt_iff₀ (by norm_num)]
    refine lt_trans p2 ?_
    norm_num

theorem graphene_within_error_bar : (pm 2.3 0.1).mem (removed q1) := by
  obtain ⟨a, b⟩ := q1_bounds
  have hp : 0 < (1 + q1) ^ 2 := by have : 0 < 1 + q1 := by linarith
                                   positivity
  have lo : (0.977 : ℝ) < 1 / (1 + q1) ^ 2 := by rw [lt_div_iff₀ hp]; nlinarith
  have hi : 1 / (1 + q1) ^ 2 < (0.978 : ℝ) := by rw [div_lt_iff₀ hp]; nlinarith
  constructor
  · show (2.3 : ℝ) - 0.1 ≤ removed q1
    unfold removed; linarith
  · show removed q1 ≤ (2.3 : ℝ) + 0.1
    unfold removed; linarith

theorem bilayer_excluded : opacity < removed (2 * q1) := by
  have h : opacity ≤ (2.3 : ℝ) + 0.1 := opacity_measured.2
  obtain ⟨a, b⟩ := q1_bounds
  have hp : 0 < (1 + 2 * q1) ^ 2 := by have : 0 < 1 + 2 * q1 := by linarith
                                       positivity
  have hi : 1 / (1 + 2 * q1) ^ 2 < (0.96 : ℝ) := by rw [div_lt_iff₀ hp]; nlinarith
  unfold removed; linarith

theorem squares (ρ L W t : ℝ) : ρ * L / (W * t) = ρ / t * (L / W) := by
  rw [div_mul_div_comm, mul_comm W t]

theorem film_balance (q : ℝ) (hq : 0 ≤ q) :
    1 / (1 + q) ^ 2 + q ^ 2 / (1 + q) ^ 2 + 2 * q / (1 + q) ^ 2 = 1 := by
  have : (1 + q) ≠ 0 := by positivity
  field_simp
  ring

theorem max_absorption (q : ℝ) (hq : 0 ≤ q) : 2 * q / (1 + q) ^ 2 ≤ 1 / 2 := by
  have hp : 0 < (1 + q) ^ 2 := by positivity
  rw [div_le_iff₀ hp]
  nlinarith [sq_nonneg (1 - q)]

/-- probes at 0, s, 2s, 3s: `V = (I R/2π) [ln(2s/s) − ln(s/2s)] = (I R/π) ln 2` -/
theorem probe_factor (s K : ℝ) (hs : 0 < s) :
    K / (2 * Real.pi) * (Real.log (2 * s / s) - Real.log (s / (2 * s))) = K / Real.pi * Real.log 2 := by
  have e1 : 2 * s / s = 2 := by field_simp
  have e2 : s / (2 * s) = (2 : ℝ)⁻¹ := by field_simp
  have hp := Real.pi_ne_zero
  rw [e1, e2, Real.log_inv]
  field_simp
  ring

theorem probe_value : (4.532 : ℝ) < Real.pi / Real.log 2 ∧ Real.pi / Real.log 2 < (4.533 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have hl : 0 < Real.log 2 := by linarith
  constructor
  · rw [lt_div_iff₀ hl]; linarith
  · rw [div_lt_iff₀ hl]; linarith

/-- equal readings `R`: `R_s = π R/ln 2` solves the van der Pauw equation -/
theorem van_der_pauw_symmetric (R : ℝ) (hR : R ≠ 0) :
    Real.exp (-(Real.pi * R / (Real.pi * R / Real.log 2))) + Real.exp (-(Real.pi * R / (Real.pi * R / Real.log 2))) = 1 := by
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have e : Real.pi * R / (Real.pi * R / Real.log 2) = Real.log 2 := by
    have := Real.pi_ne_zero
    field_simp
  rw [e, Real.exp_neg, Real.exp_log two_pos]
  norm_num

/-- readings 20 and 60 ohm: `x + x³ = 1` at `x ≈ 0.6823` -/
theorem van_der_pauw_example : (0.6823 : ℝ) + 0.6823 ^ 3 < 1 ∧ (1 : ℝ) < 0.6824 + 0.6824 ^ 3 := by
  constructor <;> norm_num

theorem drude_numbers : (624 : ℝ) < 1 / (1.602176634e-19 * 1e16) ∧ 1 / (1.602176634e-19 * 1e16) < (625 : ℝ) ∧
    (62.4 : ℝ) < 1 / (1.602176634e-19 * 1e19 * 0.01) ∧ 1 / (1.602176634e-19 * 1e19 * 0.01) < (62.5 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem copper_foil : (1.68e-8 : ℝ) / 35e-6 = 0.00048 ∧ (0.00048 : ℝ) * 500 = 0.24 := by
  constructor <;> norm_num

theorem van_der_pauw_line (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    b * (a + b + c) / ((a + b) * (b + c)) + a * c / ((a + b) * (b + c)) = 1 := by
  rw [← add_div, div_eq_one_iff_eq (by positivity)]
  ring

theorem layers_in_parallel : |(1 / (1 / 20 + 1 / 200) : ℝ) - 18.2| < 0.05 := by rw [abs_lt]; constructor <;> norm_num

theorem contact_line (Rc s : ℝ) (h1 : 2 * Rc + s * 10 = 16) (h2 : 2 * Rc + s * 30 = 28) : s = 0.6 ∧ Rc = 5 := by
  constructor <;> linarith

/-- `(1/S)∫ (J x)² R dx` over `(−S/2, S/2)`; the primitive is `x³/3` -/
theorem finger_loss (J Rs S : ℝ) (hS : S ≠ 0) : J ^ 2 * Rs * ((S / 2) ^ 3 / 3 - (-(S / 2)) ^ 3 / 3) / S = J ^ 2 * Rs * S ^ 2 / 12 := by
  first | (field_simp; done) | (field_simp; ring)

theorem finger_value : |(400 ^ 2 * 100 * (2e-3) ^ 2 / 12 : ℝ) - 5.33| < 0.01 := by rw [abs_lt]; constructor <;> norm_num

/-- `n = k²/2π`, `μ = e ℓ/(ħ k)` -/
theorem drude_quantum (k l e' hb : ℝ) (hk : k ≠ 0) (hh : hb ≠ 0) :
    k ^ 2 / (2 * Real.pi) * e' * (e' * l / (hb * k)) = e' ^ 2 / (2 * Real.pi * hb) * (k * l) := by
  have hp := Real.pi_ne_zero
  first | (field_simp; done) | (field_simp; ring)

theorem kF_l : |(25813 / 624 : ℝ) - 41.4| < 0.1 := by rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.SheetResistanceBasics
