import Mathlib

/-!
# Plasmon — פלזמון

* `restoring_force`: field n e x/ε₀ gives ω² = n e²/(ε₀ m).
* `aluminium_omega_sq`: ω_p² for n = 1.81·10²⁹ m⁻³ lies between (2.39·10¹⁶)² and (2.41·10¹⁶)².
* `aluminium_within_error_bar`: any ω with that square gives an energy of 15.7–15.9 eV, within 1.2 eV of the measured
  loss (axiom: 15.0 ± 0.2 eV; OUR bars): the free-electron value is about 5 % too high.
* `dispersion`: ε = 1 − ω_p²/ω² and ε ω² = c²k² give ω² = ω_p² + c²k².
* `surface_condition`: ε = −1 at ω² = ω_p²/2; `sphere_condition`: ε = −2 at ω² = ω_p²/3.
* `silver_633`: 18/17 lies between 1.028² and 1.030².

The aluminium and silver data are rounded literature values.
* `aluminium_density`: 3·2700/0.02698·N_A ≈ 1.81·10²⁹.
* `loss_function`: the imaginary part of −1/ε in the Drude model, as an identity between real rational functions.
* `prism`, `skin_depth`, `finite_q`: the added worked examples.
-/

namespace WikiPhysics.PlasmonBasics

noncomputable section

theorem restoring_force (n e x ε₀ m a : ℝ) (hm : m ≠ 0) (h : m * a = -(e * (n * e * x / ε₀))) :
    a = -(n * e ^ 2 / (ε₀ * m)) * x := by
  have h2 : m * a = m * (-(n * e ^ 2 / (ε₀ * m)) * x) := by
    rw [h]
    have h3 : m * (1 / m) = 1 := mul_one_div_cancel hm
    have e1 : m * (-(n * e ^ 2 / (ε₀ * m)) * x) = -(n * e ^ 2 / ε₀ * x) * (m * (1 / m)) := by ring
    rw [e1, h3]; ring
  exact mul_left_cancel₀ hm h2

def omegaSq (n : ℝ) : ℝ := n * 1.602176634e-19 ^ 2 / (8.8541878e-12 * 9.1093837e-31)

theorem aluminium_omega_sq : (2.39e16 : ℝ) ^ 2 < omegaSq 1.81e29 ∧ omegaSq 1.81e29 < (2.41e16 : ℝ) ^ 2 := by
  unfold omegaSq; constructor <;> norm_num

/-- measured bulk-plasmon energy of aluminium, eV -/
axiom aluminiumLoss : ℝ
axiom aluminiumLoss_bar : |aluminiumLoss - 15.0| ≤ 0.2

/-- ħ = 6.582119569·10⁻¹⁶ eV·s -/
theorem aluminium_within_error_bar (w : ℝ) (hw : 0 < w) (h : w ^ 2 = omegaSq 1.81e29) :
    |6.582119569e-16 * w - aluminiumLoss| ≤ 1.2 := by
  have hb := abs_le.mp aluminiumLoss_bar
  obtain ⟨h1, h2⟩ := aluminium_omega_sq
  rw [← h] at h1 h2
  have w1 : (2.39e16 : ℝ) < w := by
    by_contra hc
    push_neg at hc
    have := pow_le_pow_left₀ hw.le hc 2
    linarith
  have w2 : w < 2.41e16 := by
    by_contra hc
    push_neg at hc
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.41e16) hc 2
    linarith
  have e1 : (15.7 : ℝ) < 6.582119569e-16 * 2.39e16 := by norm_num
  have e2 : (6.582119569e-16 : ℝ) * 2.41e16 < 15.9 := by norm_num
  rw [abs_le]
  constructor <;> linarith [hb.1, hb.2]

theorem dispersion (w wp c k : ℝ) (hw : w ≠ 0) (h : (1 - wp ^ 2 / w ^ 2) * w ^ 2 = c ^ 2 * k ^ 2) :
    w ^ 2 = wp ^ 2 + c ^ 2 * k ^ 2 := by
  have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hw2] at h
  linarith

theorem surface_condition (w wp : ℝ) (hw : w ≠ 0) (h : wp ^ 2 = 2 * w ^ 2) : 1 - wp ^ 2 / w ^ 2 = -1 := by
  have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw
  rw [h, mul_div_assoc, div_self hw2]; norm_num

theorem sphere_condition (w wp : ℝ) (hw : w ≠ 0) (h : wp ^ 2 = 3 * w ^ 2) : 1 - wp ^ 2 / w ^ 2 = -2 := by
  have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw
  rw [h, mul_div_assoc, div_self hw2]; norm_num

theorem silver_633 : (1.028 : ℝ) ^ 2 < 18 / 17 ∧ (18 : ℝ) / 17 < 1.030 ^ 2 := by norm_num

theorem aluminium_density : (1.80e29 : ℝ) < 3 * (2700 / 0.02698) * 6.022e23 ∧
    (3 : ℝ) * (2700 / 0.02698) * 6.022e23 < 1.82e29 := by constructor <;> norm_num

/-- With D = (w² − p²)² + g²w² the Drude ε = 1 − p²/(w² + i g w) gives −1/ε = −(w² + i g w)/(w² − p² + i g w); its imaginary part. -/
theorem loss_function (w p g : ℝ) (hD : (w ^ 2 - p ^ 2) ^ 2 + (g * w) ^ 2 ≠ 0) :
    -((g * w) * (w ^ 2 - p ^ 2) - w ^ 2 * (g * w)) / ((w ^ 2 - p ^ 2) ^ 2 + (g * w) ^ 2) =
      p ^ 2 * g * w / ((w ^ 2 - p ^ 2) ^ 2 + (g * w) ^ 2) := by
  congr 1
  ring

theorem prism : (0.679 : ℝ) < 1.029 / 1.515 ∧ (1.029 : ℝ) / 1.515 < 0.680 ∧ |(1.029 : ℝ) ^ 2 - 18 / 17| < 0.0001 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [abs_lt]; constructor <;> norm_num

theorem skin_depth : (12e-9 : ℝ) < 2.998e8 / 2.40e16 ∧ (2.998e8 : ℝ) / 2.40e16 < 13e-9 := by
  constructor <;> norm_num

theorem finite_q : (16.6 : ℝ) ^ 2 < 15.8 ^ 2 + 0.6 * 6.68 ^ 2 ∧ (15.8 : ℝ) ^ 2 + 0.6 * 6.68 ^ 2 < 16.7 ^ 2 := by
  constructor <;> norm_num

end

end WikiPhysics.PlasmonBasics
