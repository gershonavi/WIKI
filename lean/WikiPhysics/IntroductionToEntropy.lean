import WikiPhysics.Basic

/-!
# Introduction to entropy — the Boltzmann constant before it was fixed

* Experimental axiom: the Boltzmann constant as measured before the 2019 redefinition,
  k = 1.38064852(79) × 10⁻²³ J/K (CODATA 2014). The ± 0.00000079 × 10⁻²³ is the stated
  standard uncertainty (mostly acoustic gas thermometry).
* Within: the value fixed exactly in 2019, 1.380649 × 10⁻²³ J/K, and k = R/N_A from the
  CODATA 2014 gas constant and Avogadro constant (both consistency checks).
* Excluded: Planck's 1901 value, 1.346 × 10⁻²³ J/K, the first number ever given for k.
* Worked numbers: the entropy of melting a mole of ice and the net entropy gain when a warm
  room melts it, heating water from 300 K to 310 K, the entropy of mixing two gases (2R ln 2),
  the Carnot limit, and log₂(52!) for a shuffled deck.
-/

namespace WikiPhysics.IntroductionToEntropy

/-- The Boltzmann constant, in J/K. -/
axiom kB : ℝ
axiom codata_2014 : (pm 1.38064852e-23 0.00000079e-23).mem kB

theorem si_2019_within_error_bar : (pm 1.38064852e-23 0.00000079e-23).mem (1.380649e-23 : ℝ) := by
  constructor <;> norm_num

theorem gas_constant_over_avogadro_within_error_bar :
    (pm 1.38064852e-23 0.00000079e-23).mem ((8.3144598 : ℝ) / 6.022140857e23) := by
  constructor <;> norm_num

theorem planck_1901_excluded : ¬ (pm 1.38064852e-23 0.00000079e-23).mem (1.346e-23 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

/-- Melting a mole of ice (6008 J at 273.15 K) raises its entropy by between 21.99 and 22.00 J/K. -/
theorem ice_melting : (21.99 : ℚ) < 6008 / 273.15 ∧ (6008 : ℚ) / 273.15 < 22.00 := by
  constructor <;> norm_num

/-- The room at 298.15 K loses less: the net gain is between 1.84 and 1.85 J/K. -/
theorem net_gain : (1.84 : ℚ) < 6008 / 273.15 - 6008 / 298.15 ∧ (6008 : ℚ) / 273.15 - 6008 / 298.15 < 1.85 := by
  constructor <;> norm_num

/-- Heating a mole of water (C_p = 75.3 J/(mol·K)) from 300 K to 310 K: ΔS = C_p ln(31/30),
about 2.47 J/K; the bounds 1/31 < ln(31/30) < 1/30 give 2.42 < ΔS < 2.51. -/
theorem water_heating : 2.42 < 75.3 * Real.log (31 / 30) ∧ 75.3 * Real.log (31 / 30) < 2.51 := by
  have h1 : Real.log (31 / 30) < 31 / 30 - 1 := Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
  have h2 : 1 - 1 / (31 / 30) < Real.log (31 / 30) := by
    have := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 30 / 31 by norm_num) (by norm_num)
    rw [show (30 : ℝ) / 31 = (31 / 30)⁻¹ by norm_num, Real.log_inv] at this
    norm_num at this ⊢; linarith
  constructor <;> nlinarith

/-- Mixing a mole each of two different gases: ΔS = 2R ln 2, between 11.52 and 11.53 J/K. -/
theorem mixing : 11.52 < 2 * 8.314462618 * Real.log 2 ∧ 2 * 8.314462618 * Real.log 2 < 11.53 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  constructor <;> nlinarith

/-- Carnot: an engine between boiling and freezing water converts at most 1 − 273.15/373.15,
between 26.7 % and 26.9 %, of the heat into work. -/
theorem carnot : (0.267 : ℚ) < 1 - 273.15 / 373.15 ∧ 1 - (273.15 : ℚ) / 373.15 < 0.269 := by
  constructor <;> norm_num

/-- A shuffled deck: 2²²⁵ < 52! < 2²²⁶, so it takes between 225 and 226 yes/no questions. -/
theorem deck : 2 ^ 225 < Nat.factorial 52 ∧ Nat.factorial 52 < 2 ^ 226 := by
  constructor <;> decide

/-- Two coins: of the four microstates, two give one head. -/
theorem two_coins : Nat.choose 2 1 = 2 ∧ 2 ^ 2 = 4 := by decide

end WikiPhysics.IntroductionToEntropy
