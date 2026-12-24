import WikiPhysics.Basic

/-!
# Spin Seebeck effect — the two-channel (spin-resolved thermocouple) picture

* Axiom (handbook value; the bar is ours): Seebeck coefficient of nickel at room temperature,
  S_Ni = (−19 ± 2) μV/K.
* Theory (two-current model): with spin conductivities σ↑, σ↓ and spin-resolved Seebeck
  coefficients S↑, S↓, the charge Seebeck coefficient is S = (σ↑S↑ + σ↓S↓)/(σ↑ + σ↓) and the
  spin Seebeck coefficient is S_s = S↑ − S↓. Algebra: S = S̄ + (P/2) S_s with S̄ = (S↑ + S↓)/2
  and P = (σ↑ − σ↓)/(σ↑ + σ↓).
* Worked numbers: a spin coefficient of 1 μV/K over a 20 K difference gives a spin voltage of
  20 μV; the measured charge thermopower of the illustrative channels (S↑ = −22, S↓ = −16 μV/K,
  P = 0.5) is −20.5 μV/K, inside the nickel bar (a consistency check of the illustrative
  numbers, not a test of the model).
-/

namespace WikiPhysics.SpinSeebeck

def seebeckNi : Bar := ⟨-19e-6 - 2e-6, -19e-6 + 2e-6⟩

axiom SNi : ℝ
axiom SNi_measured : seebeckNi.mem SNi

theorem two_channel (su sd Su Sd : ℝ) (h : su + sd ≠ 0) :
    (su * Su + sd * Sd) / (su + sd) = (Su + Sd) / 2 + ((su - sd) / (su + sd)) / 2 * (Su - Sd) := by
  field_simp <;> ring

/-- With P = 0.5 (σ↑ = 3, σ↓ = 1): S = (3·(−22) + (−16))/4 = −20.5 μV/K. -/
theorem illustrative_channels : ((3 : ℝ) * (-22e-6) + 1 * (-16e-6)) / (3 + 1) = -20.5e-6 := by norm_num

theorem illustrative_within : seebeckNi.mem (-20.5e-6) := by
  constructor <;> norm_num [seebeckNi]

theorem spin_voltage : (1e-6 : ℝ) * 20 = 20e-6 := by norm_num

end WikiPhysics.SpinSeebeck
