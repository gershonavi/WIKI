import WikiPhysics.Basic

/-!
# Active laser medium — two-group gain model and the iodine-stabilised He–Ne laser

* Experimental axiom: the frequency of the iodine-stabilised He–Ne laser at 633 nm
  (CIPM recommended value, component a16 / f), f = 473 612 353 604 ± 10 kHz
  (relative standard uncertainty 2.1·10⁻¹¹).
* Within: the CIPM vacuum wavelength 632.991 212 58 nm gives c/λ = 473 612 353 602.95 kHz,
  inside the bar. This is a consistency check of two published numbers, not a test of theory.
* Excluded: the familiar air wavelength 632.8 nm, mistaken for a vacuum wavelength, gives
  c/λ ≈ 4.73755·10¹⁴ Hz, far outside the bar.
* Theory (genuine algebra, no data): in the two-group model with pump and signal
  intensities p, s in units of their saturation intensities, the steady-state gain equals
  G₀ (p − V)/(1 + p + s), and the identities U − V = 1 and A/A₀ + G/G₀ = 1 hold.
* Numbers: Yb:YAG cross sections (pump 940 nm: 0.75, 0.16; signal 1030 nm: 0.12, 2.0, in
  10⁻²⁰ cm²) give V ≈ 0.0737, U ≈ 1.0737, and at p = s = 10 an efficiency ≈ 0.818.
-/

namespace WikiPhysics.ActiveLaserMedium

/-- CIPM He–Ne/I₂ frequency, Hz. -/
def heneBar : Bar := ⟨473612353604e3 - 10e3, 473612353604e3 + 10e3⟩

axiom heneFrequency : ℝ
axiom hene_measured : heneBar.mem heneFrequency

def cLight : ℝ := 299792458

theorem vacuum_wavelength_within_error_bar : heneBar.mem (cLight / 632.99121258e-9) := by
  unfold cLight
  show (473612353604e3 - 10e3 : ℝ) ≤ 299792458 / 632.99121258e-9 ∧
    (299792458 / 632.99121258e-9 : ℝ) ≤ 473612353604e3 + 10e3
  constructor <;> norm_num

theorem air_wavelength_excluded : ¬ heneBar.mem (cLight / 632.8e-9) := by
  unfold cLight
  rintro ⟨_, h⟩
  have h' : (299792458 / 632.8e-9 : ℝ) ≤ 473612353604e3 + 10e3 := h
  norm_num at h'

/-- Steady-state populations sum: with τ = 1, W_u + W_d = 1 + p + s. -/
theorem rates_sum (a b c d p s : ℝ) (hab : a + b ≠ 0) (hcd : c + d ≠ 0) :
    (p * a / (a + b) + s * c / (c + d)) + (p * b / (a + b) + s * d / (c + d) + 1)
      = 1 + p + s := by
  field_simp
  ring

/-- Steady-state gain N(n₂σ_es − n₁σ_as) equals G₀ (p − V)/(1 + p + s). -/
theorem gain_formula (N a b c d p s : ℝ) (hab : 0 < a + b) (hcd : 0 < c + d)
    (hD : a * d - b * c ≠ 0) (hp : 0 ≤ p) (hs : 0 ≤ s) :
    N * ((p * a / (a + b) + s * c / (c + d)) / (1 + p + s) * d
        - (p * b / (a + b) + s * d / (c + d) + 1) / (1 + p + s) * c)
      = N * (a * d - b * c) / (a + b) * (p - (a + b) * c / (a * d - b * c)) / (1 + p + s) := by
  have h1 : (1 + p + s) ≠ 0 := by linarith
  have h2 : a + b ≠ 0 := ne_of_gt hab
  have h3 : c + d ≠ 0 := ne_of_gt hcd
  field_simp
  ring

/-- U − V = 1. -/
theorem U_sub_V (a b c d : ℝ) (hD : a * d - b * c ≠ 0) :
    (c + d) * a / (a * d - b * c) - (a + b) * c / (a * d - b * c) = 1 := by
  rw [← sub_div, div_eq_one_iff_eq hD]
  ring

/-- A/A₀ + G/G₀ = 1 given U − V = 1. -/
theorem absorption_plus_gain (U V p s : ℝ) (hUV : U - V = 1) (hp : 0 ≤ p) (hs : 0 ≤ s) :
    (U + s) / (1 + p + s) + (p - V) / (1 + p + s) = 1 := by
  have h1 : (1 + p + s) ≠ 0 := by linarith
  rw [← add_div, div_eq_one_iff_eq h1]
  linarith

theorem ybyag_V : (0.0737 : ℝ) ≤ (0.75 + 0.16) * 0.12 / (0.75 * 2.0 - 0.16 * 0.12) ∧
    (0.75 + 0.16) * 0.12 / (0.75 * 2.0 - 0.16 * 0.12) ≤ (0.0738 : ℝ) := by
  constructor <;> norm_num

theorem ybyag_efficiency :
    (0.818 : ℝ) ≤ (940 / 1030) * (1 - 0.0737 / 10) / (1 + 1.0737 / 10) ∧
    (940 / 1030 : ℝ) * (1 - 0.0737 / 10) / (1 + 1.0737 / 10) ≤ 0.819 := by
  constructor <;> norm_num

end WikiPhysics.ActiveLaserMedium
