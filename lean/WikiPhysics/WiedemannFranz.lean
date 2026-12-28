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
* `tungsten_lattice`: the excess Lorenz number gives a lattice conductivity of 33 W/(m K). `thermoelectric_bound`: κ ≥ LσT gives ZT ≤ S²/L; `zt_value`.
* `lead_heat`: Q² = L I²(T_h² − T²) satisfies Q dQ/dT = −L T I²; `lead_value`: 0.0469 W per ampere from 300 K to 4.2 K. `alternating_sum`: 4·π²/12 = π²/3 (the series itself is not summed here).
* `copper_tau`, `copper_all`: τ, and κ = C v_F² τ/3 from n = 8.49e28 m⁻³ and E_F = 7.0 eV.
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

theorem tungsten_lattice : |(0.60e-8 * 2.04e7 * 273.15 : ℝ) - 33.4| < 0.1 := by rw [abs_lt]; constructor <;> norm_num

theorem thermoelectric_bound (S s T k L : ℝ) (hs : 0 < s) (hT : 0 < T) (hL : 0 < L) (h : L * s * T ≤ k) :
    S ^ 2 * s * T / k ≤ S ^ 2 / L := by
  have hk : 0 < k := lt_of_lt_of_le (by positivity) h
  rw [div_le_div_iff₀ hk hL]
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg S)]

theorem zt_value : (1.6 : ℝ) < (200e-6) ^ 2 / 2.443e-8 ∧ (200e-6 : ℝ) ^ 2 / 2.443e-8 < (1.7 : ℝ) := by constructor <;> norm_num

/-- derivative of `Q²/2` with respect to `T` -/
theorem lead_heat (L I Th T : ℝ) : HasDerivAt (fun t => L * I ^ 2 * (Th ^ 2 - t ^ 2) / 2) (-(L * T * I ^ 2)) T := by
  have h : HasDerivAt (fun t : ℝ => t ^ 2) (2 * T) T := by simpa using hasDerivAt_pow 2 T
  have h2 := ((h.const_sub (Th ^ 2)).const_mul (L * I ^ 2)).div_const 2
  convert h2 using 1
  ring

theorem lead_value : (0.0468 : ℝ) ^ 2 < 2.443e-8 * (300 ^ 2 - 4.2 ^ 2) ∧ 2.443e-8 * (300 ^ 2 - 4.2 ^ 2) < (0.047 : ℝ) ^ 2 := by
  constructor <;> norm_num

theorem alternating_sum : 4 * (Real.pi ^ 2 / 12) = Real.pi ^ 2 / 3 := by ring

theorem copper_tau : |(5.96e7 * 9.109e-31 / (8.49e28 * 1.602e-19 ^ 2) * 1e14 : ℝ) - 2.49| < 0.01 := by rw [abs_lt]; constructor <;> norm_num

theorem copper_all : |(4.9348 * 8.49e28 * 1.3807e-23 ^ 2 * 293 / (7.0 * 1.602e-19) * (2 * 7.0 * 1.602e-19 / 9.109e-31) *
    (5.96e7 * 9.109e-31 / (8.49e28 * 1.602e-19 ^ 2)) / 3 : ℝ) - 426| < 2 := by rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.WiedemannFranz
