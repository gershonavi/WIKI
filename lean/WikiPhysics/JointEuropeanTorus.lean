import WikiPhysics.Basic

/-!
# JET, the Joint European Torus

**Experimental axioms**
* fuel burned in the 2023 record pulse: reported as 0.21 mg; the bar ±0.005 mg is the rounding of the
  reported figure (ours);
* gain of pulse 42976 (1997): reported between 0.62 and 0.64;
* nominal toroidal field 3.45 T; the bar ±0.005 T is the rounding (ours).

Theory: the fuel mass follows from the reported 69.26 MJ and 17.59 MeV per fusion; the field follows from
Ampère's law with 51 MA in the coils. Also checked: the tritium balance of 1997, the ignition condition
(algebra and one number, with the reactivity at 15 keV taken from tables), flywheels, stored energy over power.
-/

namespace WikiPhysics.JointEuropeanTorus

open Real

noncomputable section

/-! ## Field -/

axiom Bmeas : ℝ
axiom Bmeas_bar : (pm 3.45 0.005).mem Bmeas
/-- Ampère's law, `μ₀ = 4π × 10⁻⁷` -/
def Btor (I R : ℝ) : ℝ := 4 * π * 1e-7 * I / (2 * π * R)
theorem Btor_simple (I R : ℝ) (hR : R ≠ 0) : Btor I R = 2e-7 * I / R := by
  have hp := Real.pi_ne_zero
  unfold Btor; field_simp; ring
theorem field_within_error_bar : (pm 3.45 0.005).mem (Btor 51e6 2.96) := by
  rw [Btor_simple _ _ (by norm_num)]
  constructor
  · show (3.45 : ℝ) - 0.005 ≤ _
    norm_num
  · show _ ≤ (3.45 : ℝ) + 0.005
    norm_num
theorem field_sides : Btor 51e6 2 = 5.1 ∧ Btor 51e6 4 = 2.55 := by
  rw [Btor_simple _ _ (by norm_num), Btor_simple _ _ (by norm_num)]; norm_num

/-! ## Fuel -/

def Efus : ℝ := 17.59 * 1.602177e-13
theorem Efus_value : |Efus - 2.818e-12| < 0.001e-12 := by unfold Efus; rw [abs_lt]; constructor <;> norm_num
def fusions (E : ℝ) : ℝ := E / Efus
/-- milligrams of D+T -/
def fuel (E : ℝ) : ℝ := fusions E * 5.0301 * 1.66054e-27 * 1e6
axiom fuel2023 : ℝ
axiom fuel2023_bar : (pm 0.21 0.005).mem fuel2023
theorem fusions_2023 : |fusions 69.26e6 - 2.458e19| < 0.001e19 := by
  unfold fusions Efus; rw [abs_lt]; constructor <;> norm_num
theorem fuel_within_error_bar : (pm 0.21 0.005).mem (fuel 69.26e6) := by
  unfold fuel fusions Efus
  constructor
  · show (0.21 : ℝ) - 0.005 ≤ _
    norm_num
  · show _ ≤ (0.21 : ℝ) + 0.005
    norm_num

/-! ## The 1997 campaign -/

theorem campaign : |fusions 675e6 - 2.395e20| < 0.001e20 ∧ fusions 675e6 < 2.5e20 := by
  unfold fusions Efus
  exact ⟨by rw [abs_lt]; constructor <;> norm_num, by norm_num⟩
/-- milligrams of tritium burned, and the burned fraction of 99.3 g -/
theorem tritium : |fusions 675e6 * 3.01605 * 1.66054e-27 * 1e6 - 1.2| < 0.01 := by
  unfold fusions Efus; rw [abs_lt]; constructor <;> norm_num
theorem burned_fraction : 80000 < (99.3e3 : ℝ) / 1.2 ∧ (99.3e3 : ℝ) / 1.2 < 85000 := by norm_num

axiom Q97 : ℝ
axiom Q97_bar : (pm 0.63 0.01).mem Q97
theorem gain_within_error_bar : (pm 0.63 0.01).mem (16.1 / 25.7) := by
  constructor
  · show (0.63 : ℝ) - 0.01 ≤ _
    norm_num
  · show _ ≤ (0.63 : ℝ) + 0.01
    norm_num
theorem below_breakeven : Q97 < 1 := by
  have h := Q97_bar.2
  norm_num at h; linarith
theorem confinement : |(17 : ℝ) / 25.7 - 0.66| < 0.005 := by rw [abs_lt]; constructor <;> norm_num
theorem flywheels : |2 * (3.75e9 : ℝ) / ((1000 - 575) * 1e6) - 17.6| < 0.1 := by
  rw [abs_lt]; constructor <;> norm_num
theorem alpha_power : |16.1 * (3.52 : ℝ) / 17.59 - 3.2| < 0.03 := by rw [abs_lt]; constructor <;> norm_num

/-! ## Ignition -/

/-- `(n/2)² ⟨σv⟩ E = 3nT/τ` gives `n T τ = 12 T²/(⟨σv⟩E)` -/
theorem ignition (n T τ s E : ℝ) (hn : n ≠ 0) (hτ : τ ≠ 0) (hs : s ≠ 0) (hE : E ≠ 0)
    (h : (n / 2) ^ 2 * s * E = 3 * n * T / τ) : n * T * τ = 12 * T ^ 2 / (s * E) := by
  rw [eq_div_iff hτ] at h
  have h2 : n * (n * s * E * τ) = n * (12 * T) := by linarith
  have h3 := mul_left_cancel₀ hn h2
  rw [eq_div_iff (mul_ne_zero hs hE)]
  linear_combination T * h3
theorem ignition_value : |12 * (15 : ℝ) ^ 2 / (2.74e-22 * 3520) - 2.80e21| < 0.01e21 := by
  rw [abs_lt]; constructor <;> norm_num
theorem missing_factor : 3.2 < (2.80e21 : ℝ) / 8.7e20 ∧ (2.80e21 : ℝ) / 8.7e20 < 3.3 := by norm_num

end

end WikiPhysics.JointEuropeanTorus
