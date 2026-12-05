import WikiPhysics.Basic

/-!
# Mesoscopic physics (פיזיקה מזוסקופית)

* Landauer: one spin-degenerate channel carries I = 2·e·v·(1/(2πħv))·eV = (2e²/h)V —
  the velocity cancels.
* Conductance quantum: 1/G₀ = h/(2e²) between 12906 and 12907 Ω (exact SI constants).
* von Klitzing constant: h/e² (exact since 2019) lies inside the CODATA 2014 measured bar
  25812.8074555 ± 0.0000059 Ω.
* Point-contact steps (van Wees et al. 1988; Wharam et al. 1988): step / (e²/h) = 2 within 1 %.
  Spin-degenerate channels predict 2; spinless counting (1) is excluded.
* Coulomb blockade: C = 1 fF gives E_C/k_B ≈ 0.93 K; room-temperature operation
  (E_C > 10 k_B·300 K) needs C ≲ 0.3 aF.
* Confinement: E₁ = h²/(8m*L²) for GaAs (m* = 0.067 mₑ), L = 20 nm, is about 163 K·k_B.
* Surface fraction of an n×n×n cube: 1 − ((n−2)/n)³; 48.8 % at n = 10.
-/

namespace WikiPhysics.MesoscopicPhysics

open Real

/-! ## Landauer formula -/

theorem landauer_channel (e v ħ V : ℝ) (hv : v ≠ 0) (hħ : ħ ≠ 0) (hπ : π ≠ 0) :
    2 * e * v * (1 / (2 * π * ħ * v)) * (e * V) = 2 * e ^ 2 / (2 * π * ħ) * V := by
  field_simp

theorem resistance_quantum : 12906 < h / (2 * e ^ 2) ∧ h / (2 * e ^ 2) < 12907 := by
  unfold h e; constructor <;> norm_num

/-! ## von Klitzing constant -/

/-- CODATA 2014 adjusted value of R_K, from measurements before the 2019 redefinition. -/
axiom RK_2014 : ℝ
axiom RK_2014_bar : (pm 25812.8074555 0.0000059).mem RK_2014

theorem RK_within_error_bar : (pm 25812.8074555 0.0000059).mem (h / e ^ 2) := by
  unfold Bar.mem pm h e; constructor <;> norm_num

/-! ## Quantum point contact -/

/-- Measured plateau spacing in units of e²/h (equal to 2 within about 1 %). -/
axiom stepRatio : ℝ
axiom stepRatio_bar : (Bar.mk 1.98 2.02).mem stepRatio

theorem spin_degenerate_within_error_bar : (Bar.mk 1.98 2.02).mem 2 := by
  unfold Bar.mem; norm_num

theorem spinless_excluded : ¬ (Bar.mk 1.98 2.02).mem 1 := by
  unfold Bar.mem; norm_num

/-! ## Coulomb blockade -/

theorem charging_1fF : 0.92 < e ^ 2 / (2 * 1e-15) / kB ∧ e ^ 2 / (2 * 1e-15) / kB < 0.94 := by
  unfold e kB; constructor <;> norm_num

theorem room_temperature_dot : 10 * kB * 300 < e ^ 2 / (2 * 3e-19) := by
  unfold e kB; norm_num

theorem room_temperature_fails_1aF : e ^ 2 / (2 * 1e-18) < 10 * kB * 300 := by
  unfold e kB; norm_num

/-! ## Quantum confinement -/

theorem gaas_20nm :
    160 < h ^ 2 / (8 * (0.067 * 9.1093837e-31) * (20e-9) ^ 2) / kB ∧
      h ^ 2 / (8 * (0.067 * 9.1093837e-31) * (20e-9) ^ 2) / kB < 165 := by
  unfold h kB; constructor <;> norm_num

/-! ## Surface atoms -/

theorem surface_n10 : (1 : ℚ) - ((10 - 2) / 10) ^ 3 = 61 / 125 := by norm_num

theorem surface_n4000 : (1 : ℚ) - ((4000 - 2) / 4000) ^ 3 < 0.0015 := by norm_num

end WikiPhysics.MesoscopicPhysics
