import WikiPhysics.Basic

/-!
# Wiedemann–Franz law (חוק וידמן–פרנץ)

**Experimental axiom** (10⁻⁸ V²/K²): Lorenz number of lead at 0 °C, `2.47` (standard table, no error given). The bar `± 0.05`
(2 %) is **ours**.
* `sommerfeld_within_error_bar`: `(π²/3)(k_B/e)² = 2.443` lies inside;
* `drude_excluded`: the classical value `(3/2)(k_B/e)² = 1.11` lies outside.
A second axiom, copper `2.23 ± 0.05` (same table, bar **ours**), records that the law is approximate: `copper_deviates` shows
that the ideal value lies outside this bar, `copper_ten_percent` that it is within 10 % of the measured one.

Derivations: `ratio_general` (τ cancels), `drude_ratio`, `sommerfeld_ratio` (E_F and n cancel), `channel_ratio`.
Numbers: copper at 293 K.

Not checked: the electronic heat capacity (Sommerfeld expansion), the kinetic formula, inelastic scattering, the figure.
-/

namespace WikiPhysics.WiedemannFranz

open WikiPhysics

noncomputable section

axiom Lpb : ℝ
axiom Lpb_measured : (pm 2.47 0.05).mem Lpb
axiom Lcu : ℝ
axiom Lcu_measured : (pm 2.23 0.05).mem Lcu

/-- `(k_B/e)²` in 10⁻⁸ V²/K² -/
def u : ℝ := (WikiPhysics.kB / WikiPhysics.e) ^ 2 * 1e8

lemma u_val : (0.74258 : ℝ) < u ∧ u < (0.74259 : ℝ) := by
  unfold u WikiPhysics.kB WikiPhysics.e; constructor <;> norm_num

def L0 : ℝ := Real.pi ^ 2 / 3 * u

lemma L0_val : (2.442 : ℝ) < L0 ∧ L0 < (2.444 : ℝ) := by
  obtain ⟨a, b⟩ := u_val
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have s1 : (9.869 : ℝ) < Real.pi ^ 2 := by nlinarith
  have s2 : Real.pi ^ 2 < (9.870 : ℝ) := by nlinarith
  unfold L0
  constructor <;> nlinarith

theorem sommerfeld_within_error_bar : (pm 2.47 0.05).mem L0 := by
  obtain ⟨a, b⟩ := L0_val
  constructor
  · show (2.47 : ℝ) - 0.05 ≤ L0
    linarith
  · show L0 ≤ (2.47 : ℝ) + 0.05
    linarith

theorem drude_excluded : 3 / 2 * u < Lpb := by
  have h : (2.47 : ℝ) - 0.05 ≤ Lpb := Lpb_measured.1
  have h2 := u_val.2
  linarith

theorem copper_deviates : Lcu < L0 := by
  have h : Lcu ≤ (2.23 : ℝ) + 0.05 := Lcu_measured.2
  have h2 := L0_val.1
  linarith

theorem copper_ten_percent : L0 < 1.1 * 2.23 := by
  have h2 := L0_val.2
  linarith

theorem ratio_general (C v tau n q m : ℝ) (ht : tau ≠ 0) (hn : n ≠ 0) (hq : q ≠ 0) (hm : m ≠ 0) :
    (C * v ^ 2 * tau / 3) / (n * q ^ 2 * tau / m) = m * C * v ^ 2 / (3 * n * q ^ 2) := by
  field_simp

/-- `C = (3/2) n k`, `m v² = 3 k T` -/
theorem drude_ratio (m v n q k T : ℝ) (hn : n ≠ 0) (hq : q ≠ 0) (hv : m * v ^ 2 = 3 * k * T) :
    m * (3 / 2 * n * k) * v ^ 2 / (3 * n * q ^ 2) = 3 / 2 * (k / q) ^ 2 * T := by
  have e : m * (3 / 2 * n * k) * v ^ 2 = 3 / 2 * n * k * (3 * k * T) := by rw [← hv]; ring
  rw [e]
  field_simp
  try ring

/-- `C = (π²/2) n k (kT/E_F)`, `m v² = 2 E_F` -/
theorem sommerfeld_ratio (m v n q k T EF p : ℝ) (hn : n ≠ 0) (hq : q ≠ 0) (hE : EF ≠ 0) (hv : m * v ^ 2 = 2 * EF) :
    m * (p ^ 2 / 2 * n * k * (k * T / EF)) * v ^ 2 / (3 * n * q ^ 2) = p ^ 2 / 3 * (k / q) ^ 2 * T := by
  have e : m * (p ^ 2 / 2 * n * k * (k * T / EF)) * v ^ 2 = p ^ 2 / 2 * n * k * (k * T / EF) * (2 * EF) := by
    rw [← hv]; ring
  rw [e]
  field_simp

theorem channel_ratio (p k T q hh : ℝ) (hq : q ≠ 0) (h0 : hh ≠ 0) :
    (p ^ 2 * k ^ 2 * T / (3 * hh)) / (q ^ 2 / hh) = p ^ 2 / 3 * (k / q) ^ 2 * T := by
  field_simp

theorem copper_prediction : (425 : ℝ) < 2.443e-8 * 5.96e7 * 293 ∧ 2.443e-8 * 5.96e7 * 293 < (427 : ℝ) := by
  constructor <;> norm_num

end

end WikiPhysics.WiedemannFranz
