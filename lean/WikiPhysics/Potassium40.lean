import WikiPhysics.Basic

/-!
# Potassium-40 (אשלגן-40)

Input values (ordinary definitions): half-life 1.248e9 y, abundance 0.0117 %, atomic weight 39.0983.
`activity` is the resulting activity of one gram of natural potassium, 31.7 Bq.

Experiment (axioms):
* `gammaMeas`: 30.18 ± 0.72 Bq/g, gamma spectrometry (Bin Samat et al., Phys. Med. Biol. 42, 407, 1997; published error).
  `activity_outside_one_sigma`: the calculated value lies above the published bar;
  `activity_within_three_sigma`: it lies inside three times the bar (the factor 3 is ours).
* `ec0`: ground-state capture, (0.098 ± 0.023 ± 0.010) % (KDK, PRL 131, 052503, 2023). The bar used is the linear sum of the
  two published errors, a conservative choice of ours. `old_estimate_outside_error_bar`: 0.2 % is excluded.

Derived: energy balance, the age equation `age_inverse`, the rock example, the ratio 2^(4.54/1.248) between 12 and 13,
the body numbers. Not checked: the forbiddenness estimate, the dose per decay, the heat statements.
-/

namespace WikiPhysics.Potassium40

noncomputable section

open Real

def atoms : ℝ := WikiPhysics.NA * 1.17e-4 / 39.0983
def lam : ℝ := log 2 / (1.248e9 * 3.15576e7)
def activity : ℝ := lam * atoms

theorem activity_value : (31.7 : ℝ) < activity ∧ activity < (31.73 : ℝ) := by
  have a := Real.log_two_gt_d9
  have b := Real.log_two_lt_d9
  have e : activity = log 2 * (WikiPhysics.NA * 1.17e-4 / 39.0983 / (1.248e9 * 3.15576e7)) := by
    unfold activity lam atoms; ring
  have k1 : (45.75 : ℝ) < WikiPhysics.NA * 1.17e-4 / 39.0983 / (1.248e9 * 3.15576e7) := by
    unfold WikiPhysics.NA; norm_num
  have k2 : WikiPhysics.NA * 1.17e-4 / 39.0983 / (1.248e9 * 3.15576e7) < (45.76 : ℝ) := by
    unfold WikiPhysics.NA; norm_num
  rw [e]
  constructor <;> nlinarith

axiom gammaMeas : ℝ
axiom gammaMeas_bar : (pm 30.18 0.72).mem gammaMeas

theorem activity_outside_one_sigma : gammaMeas < activity := by
  have h : gammaMeas ≤ (30.18 : ℝ) + 0.72 := gammaMeas_bar.2
  have := activity_value.1
  linarith

theorem activity_within_three_sigma : (pm 30.18 (3 * 0.72)).mem activity := by
  obtain ⟨a, b⟩ := activity_value
  constructor
  · show (30.18 : ℝ) - 3 * 0.72 ≤ activity
    linarith
  · show activity ≤ (30.18 : ℝ) + 3 * 0.72
    linarith

/-- per cent -/
axiom ec0 : ℝ
axiom ec0_bar : (pm 0.098 0.033).mem ec0

theorem old_estimate_outside_error_bar : ec0 < 0.2 := by
  have h : ec0 ≤ (0.098 : ℝ) + 0.033 := ec0_bar.2
  linarith

theorem ratio_consistent : |(0.0095 * 10.3 : ℝ) - 0.098| < 0.001 := by
  rw [abs_lt]; constructor <;> norm_num

theorem energies : (1.5044 - 1.4608 : ℝ) = 0.0436 ∧ (1.5044 - 2 * 0.511 : ℝ) = 0.4824 := by norm_num

/-- the age equation inverts `Ar = b K (e^{λt} − 1)` -/
theorem age_inverse (l b K t : ℝ) (hl : l ≠ 0) (hb : b ≠ 0) (hK : K ≠ 0) :
    log (1 + b * K * (exp (l * t) - 1) / K / b) / l = t := by
  have : 1 + b * K * (exp (l * t) - 1) / K / b = exp (l * t) := by
    field_simp
    try ring
  rw [this, Real.log_exp]
  field_simp

/-- the rock: `0.087 < ln(1 + 0.01/0.104) < 0.0962` -/
theorem rock : (0.087 : ℝ) < log (1 + 0.01 / 0.104) ∧ log (1 + 0.01 / 0.104) < (0.0962 : ℝ) := by
  have p : (0 : ℝ) < 1 + 0.01 / 0.104 := by norm_num
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos p
    have : (0.087 : ℝ) < 1 - (1 + 0.01 / 0.104)⁻¹ := by norm_num
    linarith
  · have h := Real.log_le_sub_one_of_pos p
    have : (1 + 0.01 / 0.104 : ℝ) - 1 < 0.0962 := by norm_num
    linarith

lemma two_36 : (12 : ℝ) < (2 : ℝ) ^ (3.6 : ℝ) := by
  have e : ((2 : ℝ) ^ (3.6 : ℝ)) ^ 5 = 2 ^ 18 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [show (3.6 : ℝ) * ((5 : ℕ) : ℝ) = ((18 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine lt_of_pow_lt_pow_left₀ 5 (by positivity) ?_
  rw [e]; norm_num

lemma two_37 : (2 : ℝ) ^ (3.7 : ℝ) < 13 := by
  have e : ((2 : ℝ) ^ (3.7 : ℝ)) ^ 10 = 2 ^ 37 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [show (3.7 : ℝ) * ((10 : ℕ) : ℝ) = ((37 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine lt_of_pow_lt_pow_left₀ 10 (by norm_num) ?_
  rw [e]; norm_num

theorem early_earth : (12 : ℝ) < (2 : ℝ) ^ (4.54 / 1.248 : ℝ) ∧ (2 : ℝ) ^ (4.54 / 1.248 : ℝ) < 13 := by
  constructor
  · exact lt_of_lt_of_le two_36 (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  · exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)) two_37

theorem body : (140 * 31.7 : ℝ) = 4438 ∧ (0.0134 : ℝ) < 4440 * 3.156e7 * 0.6 * 1.602e-13 ∧
    4440 * 3.156e7 * 0.6 * 1.602e-13 < (0.0136 : ℝ) := by norm_num

end

end WikiPhysics.Potassium40
