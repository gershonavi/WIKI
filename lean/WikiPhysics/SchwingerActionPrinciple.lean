import WikiPhysics.Basic

/-!
# Schwinger's quantum action principle — worked algebra

* the boundary generator G = p δq reproduces δq = i[G, q] exactly when [q, p] = i;
* the Feynman Green's function of the oscillator, D(t) = (i/2mω) e^{−iω|t|}: the jump of its
  derivative at t = 0 gives m·A·(−2iω) = 1 for A = i/(2mω);
* the kicked oscillator: vacuum persistence |⟨0|0⟩_J|² = e^{−n̄} with n̄ = p₀²/(2mħω),
  which equals the classical energy p₀²/2m divided by ħω;
* the zero-dimensional Schwinger–Dyson identity ⟨φ S'(φ)⟩ = 1 for S = φ²/2 + gφ⁴/24;
* Schwinger's anomalous magnetic moment α/2π compared with Kusch–Foley (1948).
-/

namespace WikiPhysics.SchwingerActionPrinciple

open Complex

/-- If [q, p] = i (as a c-number c = i), then i·δq·[p, q] = i·δq·(−c) = δq. -/
theorem generator_consistent (δq : ℂ) : I * δq * (-I) = δq := by
  linear_combination (-δq) * Complex.I_mul_I

/-- Feynman Green's function amplitude: with A = i/(2mω), the delta-function produced by the
kink of e^{−iω|t|} has coefficient m·A·(−2iω) = 1. -/
theorem feynman_amplitude (m ω : ℂ) (hm : m ≠ 0) (hω : ω ≠ 0) :
    m * (I / (2 * m * ω)) * (-2 * I * ω) = 1 := by
  have h : (2 : ℂ) * m * ω ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hm) hω
  rw [show m * (I / (2 * m * ω)) * (-2 * I * ω) = -(I * I) * ((2 * m * ω) / (2 * m * ω)) by ring,
    div_self h, Complex.I_mul_I]
  ring

/-- Kicked oscillator: n̄ = p₀²/(2mħω) equals (p₀²/2m)/(ħω). -/
theorem kick_mean (p m ħ ω : ℝ) (hm : m ≠ 0) (hħ : ħ ≠ 0) (hω : ω ≠ 0) :
    p ^ 2 / (2 * m * ħ * ω) = (p ^ 2 / (2 * m)) / (ħ * ω) := by
  field_simp

/-- In the worked example p₀ = m = ħ = ω = 1, so n̄ = 1/2. -/
theorem kick_example : (1 : ℝ) ^ 2 / (2 * 1 * 1 * 1) = 1 / 2 := by norm_num

/-- Zero-dimensional Schwinger–Dyson: S'(φ) = φ + gφ³/6, so φ·S'(φ) = φ² + (g/6)φ⁴;
integrating d/dφ(φ e^{−S}) = (1 − φS') e^{−S} to zero gives ⟨φ²⟩ + (g/6)⟨φ⁴⟩ = 1. -/
theorem sd_integrand (g φ : ℝ) : φ * (φ + g / 6 * φ ^ 3) = φ ^ 2 + g / 6 * φ ^ 4 := by ring

/-- Numerical check at g = 1: ⟨φ²⟩ = 0.75051, ⟨φ⁴⟩ = 1.49693, sum within 10⁻⁴ of 1. -/
theorem sd_numeric : |0.75051 + 1 / 6 * 1.49693 - (1 : ℝ)| < 1e-4 := by
  rw [abs_lt]; constructor <;> norm_num

/-- Schwinger 1948: a_e = α/2π, with 1/α = 137.035999: g/2 = 1 + α/2π ∈ (1.00116, 1.00117)
(π bounds 3.141592 < π < 3.141593). -/
theorem schwinger_bounds :
    (1.00116 : ℝ) < 1 + 1 / (2 * Real.pi * 137.035999) ∧
    1 + 1 / (2 * Real.pi * 137.035999) < (1.00117 : ℝ) := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hp : 0 < 2 * Real.pi * 137.035999 := by positivity
  constructor
  · have : (1 : ℝ) / (2 * Real.pi * 137.035999) > 0.00116 := by
      rw [gt_iff_lt, lt_div_iff₀ hp]; nlinarith
    linarith
  · have : (1 : ℝ) / (2 * Real.pi * 137.035999) < 0.00117 := by
      rw [div_lt_iff₀ hp]; nlinarith
    linarith

/-- Kusch & Foley (1948): g/2 = 1.00119 ± 0.00005. -/
axiom gHalf : ℝ
axiom gHalf_measured : (pm 1.00119 0.00005).mem gHalf

theorem schwinger_within_error_bar : (pm 1.00119 0.00005).mem (1 + 1 / (2 * Real.pi * 137.035999)) := by
  obtain ⟨h1, h2⟩ := schwinger_bounds
  constructor
  · change (1.00119 : ℝ) - 0.00005 ≤ _; linarith
  · change _ ≤ (1.00119 : ℝ) + 0.00005; linarith

/-- The Dirac value g/2 = 1 is excluded. -/
theorem dirac_excluded : ¬ (pm 1.00119 0.00005).mem 1 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

end WikiPhysics.SchwingerActionPrinciple
