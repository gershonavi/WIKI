import Mathlib

/-!
# von Klitzing constant — קבוע פון קליצינג

* `RK_value`: R_K = h/e² with the exact SI values of h and e, to six decimals.
* `plateau`: B/(n e) with n = ν e B/h equals R_K/ν, for every B ≠ 0.
* `level_degeneracy`: (m/2πħ²)·ħ(eB/m) = eB/(2πħ).
* `recorder`: a 1 MΩ recorder in parallel with h/e² reads 25163 Ω.
* `shift_1990`: the relative difference from R_K-90 = 25812.807 Ω is between 1.77e-8 and 1.79e-8.
* `josephson`: K_J² R_K = 4/h.
* `alpha_relation`: with μ₀ = 4π·10⁻⁷ and 1/α = 137.035999177 (CODATA 2022, central value), μ₀c/(2α)
  agrees with h/e² to better than 2·10⁻⁵ Ω.

Experimental axiom: the 1980 mean Hall resistance h/4e² = 6453.22 ± 0.10 Ω (von Klitzing, Dorda, Pepper,
published bar). `quarter_within_error_bar`: the exact value lies inside; `half_or_third_excluded`: h/3e² does
not. `second_result_1980`: the sharper 1980 value 6453.17 ± 0.02 is 1.5–1.7 bars away; this is recorded as
arithmetic, not as an axiom.
-/

namespace WikiPhysics.VonKlitzingConstant

noncomputable section

open Real

def h : ℝ := 6.62607015e-34
def e : ℝ := 1.602176634e-19
def RK : ℝ := h / e ^ 2

theorem RK_value : (25812.807459 : ℝ) < RK ∧ RK < 25812.807460 := by
  unfold RK h e; constructor <;> norm_num

theorem plateau (B hh ee nu : ℝ) (hB : B ≠ 0) (h1 : hh ≠ 0) (h2 : ee ≠ 0) (h3 : nu ≠ 0) :
    B / (nu * ee * B / hh * ee) = hh / ee ^ 2 / nu := by
  first | (field_simp; ring) | field_simp

theorem level_degeneracy (m hb ee B : ℝ) (h1 : m ≠ 0) (h2 : hb ≠ 0) :
    m / (2 * π * hb ^ 2) * (hb * (ee * B / m)) = ee * B / (2 * π * hb) := by
  have hp : π ≠ 0 := Real.pi_ne_zero
  first | (field_simp; ring) | field_simp

theorem recorder :
    (25163 : ℝ) < RK * 1e6 / (RK + 1e6) ∧ RK * 1e6 / (RK + 1e6) < 25164 := by
  obtain ⟨a, b⟩ := RK_value
  have p : (0 : ℝ) < RK + 1e6 := by linarith
  constructor
  · rw [lt_div_iff₀ p]; nlinarith
  · rw [div_lt_iff₀ p]; nlinarith

theorem example_field :
    (6.20 : ℝ) < 3e15 * h / (2 * e) ∧ 3e15 * h / (2 * e) < 6.21 := by
  unfold h e; constructor <;> norm_num

theorem shift_1990 :
    (1.77e-8 : ℝ) < RK / 25812.807 - 1 ∧ RK / 25812.807 - 1 < 1.79e-8 := by
  unfold RK h e; constructor <;> norm_num

theorem josephson (hh ee : ℝ) (h1 : hh ≠ 0) (h2 : ee ≠ 0) :
    (2 * ee / hh) ^ 2 * (hh / ee ^ 2) = 4 / hh := by
  first | (field_simp; ring) | field_simp

theorem alpha_relation :
    |4 * π * 1e-7 * 299792458 * 137.035999177 / 2 - RK| < 2e-5 := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  obtain ⟨a, b⟩ := RK_value
  rw [abs_lt]; constructor <;> linarith

/-- mean Hall resistance at ν = 4 in the 1980 paper, in ohm -/
axiom R1980 : ℝ
/-- 6453.22 ± 0.10 Ω -/
axiom R1980_bar : |R1980 - 6453.22| ≤ 0.10

theorem quarter_within_error_bar : |RK / 4 - 6453.22| ≤ 0.10 := by
  obtain ⟨a, b⟩ := RK_value
  rw [abs_le]; constructor <;> linarith

theorem half_or_third_excluded : R1980 ≠ RK / 3 := by
  intro hh
  have b := R1980_bar
  obtain ⟨a, _⟩ := RK_value
  rw [hh, abs_le] at b
  linarith [b.2]

theorem second_result_1980 :
    1.5 * 0.02 < RK / 4 - 6453.17 ∧ RK / 4 - 6453.17 < 1.7 * 0.02 := by
  obtain ⟨a, b⟩ := RK_value
  constructor <;> linarith

end

end WikiPhysics.VonKlitzingConstant
