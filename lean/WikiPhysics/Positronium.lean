import WikiPhysics.Basic

/-!
# Positronium (פוזיטרוניום)

* **Measured values (axioms).**
  - `alpha`: CODATA 2022 fine-structure constant `7.2973525643(11) × 10⁻³` (published bar).
  - `mec2`: CODATA 2022 electron rest energy `510998.95069(16) eV` (published bar).
  - `hfs_meas`: the ground-state hyperfine interval of positronium. Measurements give
    203.3875(16) GHz (1984) and 203.3942(16) GHz (2014) (values quoted from memory); the axiom
    is the interval `203.39 ± 0.015 GHz`, a bar of **ours** that contains both.
  - `tau_oPs`: the ortho-positronium lifetime `142.05 ± 0.02 ns` (as given in the English article).
* **Theory vs experiment.**
  - `hfs_first_order_within_error_bar`: `ν = (7/12) α⁴ m c²/h · [1 − (α/π)(32/21 + (6/7) ln 2)]`
    lies in `(203.380, 203.382) GHz`, inside the bar.
  - `hfs_lowest_order_outside_error_bar`: without the radiative correction, `(7/12) α⁴ m c²/h > 204 GHz`.
  - `ore_powell_outside_error_bar`: the lowest-order (Ore–Powell) o-Ps decay rate
    `Γ₀ = 4(π² − 9) α⁶ m c²/(9h)` (that is `2(π² − 9) α⁶ m c²/(9πħ)`) exceeds `7.19 × 10⁶ s⁻¹`,
    so `1/Γ₀ < 139.1 ns`, outside the lifetime bar: radiative corrections are needed.
* **Numbers.** `E₁ = −13.605693/2`, `E₂ = E₁/4`, the 1S–2S interval `(3/4)·6.8028 = 5.1021 eV`;
  the photon energy of 2-photon decay `m c²` in `(510998.95, 510998.951) eV`.
* **Not checked.** The derivation of the hyperfine and decay formulas (quoted from the QED
  literature), the higher-order corrections, the energies of 3-photon decay, and the history.
-/

namespace WikiPhysics.Positronium
open WikiPhysics

noncomputable section

axiom alpha : ℝ
axiom alpha_bar : (pm 7.2973525643e-3 0.0000000011e-3).mem alpha
axiom mec2 : ℝ
axiom mec2_bar : (pm 510998.95069 0.00016).mem mec2

/-- Planck constant in eV s (exact). -/
def hE : ℝ := h / e

axiom hfs_meas : ℝ
/-- `203.39 ± 0.015 GHz` (our bar). -/
axiom hfs_meas_bar : (pm 203.39e9 0.015e9).mem hfs_meas

axiom tau_oPs : ℝ
/-- `142.05 ± 0.02 ns`. -/
axiom tau_oPs_bar : (pm 142.05e-9 0.02e-9).mem tau_oPs

lemma alpha_b : 7.29735256e-3 < alpha ∧ alpha < 7.29735257e-3 := by
  obtain ⟨a, b⟩ := alpha_bar
  constructor <;> linarith

lemma mec2_b : 510998.95 < mec2 ∧ mec2 < 510998.951 := by
  obtain ⟨a, b⟩ := mec2_bar
  constructor <;> linarith

/-- Lowest-order hyperfine interval (Hz). -/
def hfs0 : ℝ := 7 / 12 * alpha ^ 4 * mec2 / hE

/-- The bracket `32/21 + (6/7) ln 2`. -/
def Kh : ℝ := 32 / 21 + 6 / 7 * Real.log 2

/-- First-order hyperfine interval. -/
def hfs1 : ℝ := hfs0 * (1 - alpha * Kh / Real.pi)

lemma hfs0_b : 204.386e9 < hfs0 ∧ hfs0 < 204.387e9 := by
  obtain ⟨a1, a2⟩ := alpha_b
  obtain ⟨m1, m2⟩ := mec2_b
  have p1 : (7.29735256e-3 : ℝ) ^ 4 < alpha ^ 4 := pow_lt_pow_left₀ a1 (by norm_num) (by norm_num)
  have p2 : alpha ^ 4 < (7.29735257e-3 : ℝ) ^ 4 := pow_lt_pow_left₀ a2 (by linarith) (by norm_num)
  have q1 : (7.29735256e-3 : ℝ) ^ 4 * 510998.95 < alpha ^ 4 * mec2 :=
    mul_lt_mul'' p1 m1 (by norm_num) (by norm_num)
  have q2 : alpha ^ 4 * mec2 < (7.29735257e-3 : ℝ) ^ 4 * 510998.951 :=
    mul_lt_mul'' p2 m2 (by positivity) (by linarith)
  have e1 : hfs0 = 7 / 12 * (alpha ^ 4 * mec2) / hE := by unfold hfs0; ring
  rw [e1]
  have hpos : (0 : ℝ) < hE := by unfold hE h e; norm_num
  constructor
  · rw [lt_div_iff₀ hpos]; unfold hE h e at *; nlinarith
  · rw [div_lt_iff₀ hpos]; unfold hE h e at *; nlinarith

lemma Kh_b : 2.11793 < Kh ∧ Kh < 2.11794 := by
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  unfold Kh
  constructor <;> linarith

lemma corr_b : 0.99508 < 1 - alpha * Kh / Real.pi ∧ 1 - alpha * Kh / Real.pi < 0.995081 := by
  obtain ⟨a1, a2⟩ := alpha_b
  obtain ⟨k1, k2⟩ := Kh_b
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hpi : 0 < Real.pi := Real.pi_pos
  have u1 : alpha * Kh < 7.29735257e-3 * 2.11794 := mul_lt_mul'' a2 k2 (by linarith) (by linarith)
  have u2 : 7.29735256e-3 * 2.11793 < alpha * Kh := mul_lt_mul'' a1 k1 (by norm_num) (by norm_num)
  constructor
  · have : alpha * Kh / Real.pi < 0.00492 := by
      rw [div_lt_iff₀ hpi]; nlinarith
    linarith
  · have : 0.004919 < alpha * Kh / Real.pi := by
      rw [lt_div_iff₀ hpi]; nlinarith
    linarith

theorem hfs_first_order_within_error_bar : (pm 203.39e9 0.015e9).mem hfs1 := by
  obtain ⟨h1, h2⟩ := hfs0_b
  obtain ⟨c1, c2⟩ := corr_b
  have lo : 204.386e9 * 0.99508 < hfs1 := by
    unfold hfs1; exact mul_lt_mul'' h1 c1 (by norm_num) (by norm_num)
  have hi : hfs1 < 204.387e9 * 0.995081 := by
    unfold hfs1; exact mul_lt_mul'' h2 c2 (by linarith) (by linarith)
  unfold pm Bar.mem
  constructor <;> nlinarith

theorem hfs_lowest_order_outside_error_bar : ¬ (pm 203.39e9 0.015e9).mem hfs0 := by
  obtain ⟨h1, _⟩ := hfs0_b
  unfold pm Bar.mem
  rintro ⟨_, h⟩
  linarith

/-- Lowest-order (Ore–Powell) o-Ps decay rate, s⁻¹. -/
def gamma0 : ℝ := 4 * (Real.pi ^ 2 - 9) * alpha ^ 6 * mec2 / (9 * hE)

theorem ore_powell_rate : 7.19e6 < gamma0 := by
  obtain ⟨a1, _⟩ := alpha_b
  obtain ⟨m1, _⟩ := mec2_b
  have p1 := Real.pi_gt_d6
  have s1 : (3.141592 : ℝ) ^ 2 - 9 < Real.pi ^ 2 - 9 := by nlinarith
  have s0 : (0 : ℝ) < (3.141592 : ℝ) ^ 2 - 9 := by norm_num
  have p6 : (7.29735256e-3 : ℝ) ^ 6 < alpha ^ 6 := pow_lt_pow_left₀ a1 (by norm_num) (by norm_num)
  have q1 : ((3.141592 : ℝ) ^ 2 - 9) * (7.29735256e-3 : ℝ) ^ 6 < (Real.pi ^ 2 - 9) * alpha ^ 6 :=
    mul_lt_mul'' s1 p6 s0.le (by norm_num)
  have q2 : ((3.141592 : ℝ) ^ 2 - 9) * (7.29735256e-3 : ℝ) ^ 6 * 510998.95 <
      (Real.pi ^ 2 - 9) * alpha ^ 6 * mec2 :=
    mul_lt_mul'' q1 m1 (by positivity) (by norm_num)
  have e1 : gamma0 = 4 * ((Real.pi ^ 2 - 9) * alpha ^ 6 * mec2) / (9 * hE) := by unfold gamma0; ring
  rw [e1]
  have hpos : (0 : ℝ) < 9 * hE := by unfold hE h e; norm_num
  rw [lt_div_iff₀ hpos]
  unfold hE h e at *
  nlinarith

theorem ore_powell_outside_error_bar : ¬ (pm 142.05e-9 0.02e-9).mem (1 / gamma0) := by
  have hg := ore_powell_rate
  have hpos : 0 < gamma0 := by linarith
  have : 1 / gamma0 < 139.1e-9 := by
    rw [div_lt_iff₀ hpos]; nlinarith
  unfold pm Bar.mem
  rintro ⟨h1, _⟩
  linarith

/-! ## Numbers -/

theorem levels : (-13.605693 : ℝ) / 2 = -6.8028465 ∧ (-6.8028465 : ℝ) / 4 = -1.700711625 := by
  constructor <;> norm_num

theorem one_s_two_s : 5.1021 < (3 / 4 : ℝ) * 6.8028465 ∧ (3 / 4 : ℝ) * 6.8028465 < 5.1022 := by
  constructor <;> norm_num

end

end WikiPhysics.Positronium
