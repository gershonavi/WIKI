import Mathlib

/-!
# Langmuir probe (גשש לנגמיור)

What is checked:
* `presheath_factor`: `0.6065 < e^{−1/2} < 0.6066` (the 0.61 in the Bohm current), from
  `exp(1/2)² = e` and Mathlib's bounds on `e`.
* `floating_ratio_sq`: `(4·0.61)²·(T/mᵢ)/(8T/(π mₑ)) = 2.44²·π mₑ/(8 mᵢ)`, so the temperature
  cancels in the floating-potential condition.
* `floating_from_exp`: if `exp(x/T) = r` with `T > 0`, then `x = T ln r`.
* `hydrogen_ratio_within_error_bar`: from the CODATA bar on `mₚ/mₑ`, the hydrogen floating
  ratio `r = 2.44 √(π/(8 mₚ/mₑ))` satisfies `0.0356 < r < 0.0358` (stated for `r²`).
* `argon_sound_speed`, `argon_density`: `c_s` between 2691 and 2692 m/s for `T_e = 3 eV`
  in argon, and `n = I/(0.61 e c_s A)` between 3.80e17 and 3.81e17 m⁻³ for `I = 0.1 mA`,
  `A = 1 mm²`.
* `electron_saturation`: `v̄ₑ² = 8kT/(π mₑ)` lies between `(1.15e6)²` and `(1.17e6)²`, and
  `electron_current`: `¼ e n v̄ A` lies between 17.5 and 17.9 mA for `n = 3.8e17`.
* `debye_check`: `λ_D` between 20.8 and 21.0 μm.
* `double_probe_slope`, `triple_probe`: `I/(2T)` = 16.6–16.7 μA/V and `2.08/ln 2` between
  3.00 and 3.01 V.

**Experimental axiom (published bar).** `proton_electron_mass_ratio`: CODATA 2018 gives
`mₚ/mₑ = 1836.15267343(11)`; the axiom uses the interval 1836.15267331–1836.15267355. Probe
area, currents, temperature and the argon mass are illustrative inputs; SI constants are exact
or CODATA values used as inputs.

Not checked: the Bohm criterion itself, the sheath and presheath theory, the tanh law of the
double probe, the triple-probe `ln 2` derivation, OML theory and the figure.
-/

namespace WikiPhysics.LangmuirProbe

noncomputable section

theorem presheath_factor : (0.6065 : ℝ) < Real.exp (-1 / 2) ∧ Real.exp (-1 / 2) < (0.6066 : ℝ) := by
  have hx : 0 < Real.exp (1 / 2) := Real.exp_pos _
  have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]; norm_num
  have e1 := Real.exp_one_gt_d9
  have e2 := Real.exp_one_lt_d9
  have l1 : (1.6487 : ℝ) < Real.exp (1 / 2) := by nlinarith
  have l2 : Real.exp (1 / 2) < (1.6488 : ℝ) := by nlinarith
  have hneg : Real.exp (-1 / 2) = 1 / Real.exp (1 / 2) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.exp_neg]; ring
  rw [hneg]
  constructor
  · rw [lt_div_iff₀ hx]; nlinarith
  · rw [div_lt_iff₀ hx]; nlinarith

theorem floating_ratio_sq (T mi me : ℝ) (hT : T ≠ 0) (hi : mi ≠ 0) (he : me ≠ 0) :
    (4 * 0.61) ^ 2 * (T / mi) / (8 * T / (Real.pi * me)) = 2.44 ^ 2 * (Real.pi * me / (8 * mi)) := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  first | (field_simp; ring) | field_simp

theorem floating_from_exp (x T r : ℝ) (hT : 0 < T) (h : Real.exp (x / T) = r) :
    x = T * Real.log r := by
  rw [← h, Real.log_exp]
  have : T ≠ 0 := ne_of_gt hT
  first | (field_simp; ring) | field_simp

/-- Proton-to-electron mass ratio (CODATA 2018), published bar. -/
axiom muPE : ℝ
axiom proton_electron_mass_ratio : (1836.15267331 : ℝ) < muPE ∧ muPE < (1836.15267355 : ℝ)

theorem hydrogen_ratio_within_error_bar :
    (0.0356 : ℝ) ^ 2 < 2.44 ^ 2 * (Real.pi / (8 * muPE)) ∧
      2.44 ^ 2 * (Real.pi / (8 * muPE)) < (0.0358 : ℝ) ^ 2 := by
  obtain ⟨m1, m2⟩ := proton_electron_mass_ratio
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hm : 0 < 8 * muPE := by linarith
  constructor
  · rw [show (2.44 : ℝ) ^ 2 * (Real.pi / (8 * muPE)) = (2.44 ^ 2 * Real.pi) / (8 * muPE) by ring]
    rw [lt_div_iff₀ hm]; nlinarith
  · rw [show (2.44 : ℝ) ^ 2 * (Real.pi / (8 * muPE)) = (2.44 ^ 2 * Real.pi) / (8 * muPE) by ring]
    rw [div_lt_iff₀ hm]; nlinarith

def qe : ℝ := 1.602176634e-19
def amu : ℝ := 1.66053906660e-27
def me : ℝ := 9.1093837015e-31

theorem argon_sound_speed :
    (2691 : ℝ) ^ 2 < 3 * qe / (39.948 * amu) ∧ 3 * qe / (39.948 * amu) < (2692 : ℝ) ^ 2 := by
  unfold qe amu
  constructor <;> norm_num

theorem argon_density (cs : ℝ) (h1 : (2691 : ℝ) < cs) (h2 : cs < 2692) :
    (3.80e17 : ℝ) < 1e-4 / (0.61 * qe * cs * 1e-6) ∧ 1e-4 / (0.61 * qe * cs * 1e-6) < (3.81e17 : ℝ) := by
  unfold qe
  have hp : 0 < 0.61 * 1.602176634e-19 * cs * 1e-6 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem electron_saturation :
    (1.15e6 : ℝ) ^ 2 < 8 * 3 * qe / (Real.pi * me) ∧ 8 * 3 * qe / (Real.pi * me) < (1.17e6 : ℝ) ^ 2 := by
  unfold qe me
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : 0 < Real.pi * 9.1093837015e-31 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem electron_current (v : ℝ) (h1 : (1.15e6 : ℝ) < v) (h2 : v < 1.17e6) :
    (17.5e-3 : ℝ) < 1 / 4 * qe * 3.8e17 * v * 1e-6 ∧ 1 / 4 * qe * 3.8e17 * v * 1e-6 < (17.9e-3 : ℝ) := by
  unfold qe
  constructor <;> nlinarith

theorem debye_check :
    (20.8e-6 : ℝ) ^ 2 < 8.8541878128e-12 * 3 / (3.8e17 * qe) ∧
      8.8541878128e-12 * 3 / (3.8e17 * qe) < (21.0e-6 : ℝ) ^ 2 := by
  unfold qe
  constructor <;> norm_num

theorem double_probe_slope : (16.6e-6 : ℝ) < 1e-4 / (2 * 3) ∧ 1e-4 / (2 * 3) < (16.7e-6 : ℝ) := by
  constructor <;> norm_num

theorem triple_probe : (3.00 : ℝ) < 2.08 / Real.log 2 ∧ 2.08 / Real.log 2 < (3.01 : ℝ) := by
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have hl : 0 < Real.log 2 := by linarith
  constructor
  · rw [lt_div_iff₀ hl]; nlinarith
  · rw [div_lt_iff₀ hl]; nlinarith

end

end WikiPhysics.LangmuirProbe
