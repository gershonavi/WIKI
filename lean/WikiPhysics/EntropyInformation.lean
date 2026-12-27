import WikiPhysics.Basic

/-!
# Entropy in information theory (אנטרופיה (תורת המידע))

Checks of the worked examples of the article.

* **Gibbs inequality, two outcomes**: `p log(q/p) + (1−p) log((1−q)/(1−p)) ≤ 0` for
  `0 < p, q < 1`, from `log x ≤ x − 1`; hence `H_b(p) ≤ log 2` (maximum at the fair coin).
* **Fair coin**: `H = −2 · ½ log₂ ½ = 1` bit.
* **Four-letter code** A, B, C, D with probabilities 0.70, 0.26, 0.02, 0.02 and code words
  0, 10, 110, 111: Kraft sum `1/2 + 1/4 + 1/8 + 1/8 = 1`, average length `1.34` bits.
* **Chain rule** (symbolic): `−log(p q) = −log p − log q`, the additivity of surprisal.
* **Landauer bound**: `k_B ln 2` between `9.56` and `9.58 × 10⁻²⁴ J/K`;
  at `300 K`, `k_B T ln 2` between `2.87` and `2.88 × 10⁻²¹ J`.
* **Exclusion theorem**: Shannon's 1951 estimate for the entropy of printed English,
  `0.6` to `1.3` bits per character, is an experimental axiom (published range, taken as the bar);
  we prove that the value for independent, equally likely 27 symbols, `log₂ 27`, lies outside it.
-/

namespace WikiPhysics.EntropyInformation

open Real

theorem gibbs_two (p q : ℝ) (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q) (hq1 : q < 1) :
    p * Real.log (q / p) + (1 - p) * Real.log ((1 - q) / (1 - p)) ≤ 0 := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos hq hp)
  have h2 := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0:ℝ) < 1 - q) (by linarith : (0:ℝ) < 1 - p))
  have e1 : p * (q / p - 1) = q - p := by field_simp
  have e2 : (1 - p) * ((1 - q) / (1 - p) - 1) = p - q := by
    have : (1 - p) ≠ 0 := by linarith
    field_simp; ring
  have a1 : p * Real.log (q / p) ≤ p * (q / p - 1) := mul_le_mul_of_nonneg_left h1 hp.le
  have a2 : (1 - p) * Real.log ((1 - q) / (1 - p)) ≤ (1 - p) * ((1 - q) / (1 - p) - 1) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  linarith

/-- binary entropy in nats -/
noncomputable def Hb (p : ℝ) : ℝ := -(p * Real.log p) - (1 - p) * Real.log (1 - p)

theorem Hb_le_log_two (p : ℝ) (hp : 0 < p) (hp1 : p < 1) : Hb p ≤ Real.log 2 := by
  have g := gibbs_two p (1 / 2) hp hp1 (by norm_num) (by norm_num)
  have hp' : (1 - p) ≠ 0 := by linarith
  have l1 : Real.log (1 / 2 / p) = -Real.log 2 - Real.log p := by
    rw [Real.log_div (by norm_num) hp.ne', one_div, Real.log_inv]
  have l2 : Real.log ((1 - 1 / 2) / (1 - p)) = -Real.log 2 - Real.log (1 - p) := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.log_div (by norm_num) hp', one_div, Real.log_inv]
  rw [l1, l2] at g
  unfold Hb
  nlinarith

theorem fair_coin_bits : Hb (1 / 2) / Real.log 2 = 1 := by
  unfold Hb
  have h : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have h2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h2, h]
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp; ring

theorem kraft_four : (1 / 2 : ℝ) + 1 / 4 + 1 / 8 + 1 / 8 = 1 := by norm_num

theorem average_length : (0.70 : ℝ) * 1 + 0.26 * 2 + 0.02 * 3 + 0.02 * 3 = 1.34 := by norm_num

theorem surprisal_additive (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    -Real.log (p * q) = -Real.log p + -Real.log q := by
  rw [Real.log_mul hp.ne' hq.ne']; ring

theorem landauer_kB : 9.56e-24 < kB * Real.log 2 ∧ kB * Real.log 2 < 9.58e-24 := by
  have l1 := Real.log_two_gt_d9; have l2 := Real.log_two_lt_d9
  unfold kB; constructor <;> nlinarith

theorem landauer_300 : 2.87e-21 < kB * 300 * Real.log 2 ∧ kB * 300 * Real.log 2 < 2.88e-21 := by
  have l1 := Real.log_two_gt_d9; have l2 := Real.log_two_lt_d9
  unfold kB; constructor <;> nlinarith

/-! ## Entropy of English -/

axiom Henglish : ℝ
/-- Shannon (1951): between 0.6 and 1.3 bits per character. -/
axiom Henglish_bar : (⟨0.6, 1.3⟩ : Bar).mem Henglish

theorem uniform27_outside_error_bar : ¬ (⟨0.6, 1.3⟩ : Bar).mem (Real.log 27 / Real.log 2) := by
  rintro ⟨_, hb⟩
  have l2 := Real.log_two_lt_d9
  have l2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9; linarith
  have l27 : Real.log 27 = 3 * Real.log 3 := by
    rw [show (27 : ℝ) = 3 ^ 3 by norm_num, Real.log_pow]; norm_num
  rw [div_le_iff₀ l2p, l27] at hb
  nlinarith

end WikiPhysics.EntropyInformation
