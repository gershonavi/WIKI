import WikiPhysics.Basic

/-!
# גבול קלאסי — when quantum effects become negligible

* Uncertainty `Δv ≥ ħ/(2 m Δx)`: a baseball localized to 1 μm vs an electron localized to 0.1 nm.
* Ehrenfest: for a quadratic potential `⟨V'(x)⟩ = V'(⟨x⟩)` exactly (linearity); for a cubic force
  `⟨x³⟩ − ⟨x⟩³ = 3⟨x⟩σ² + κ₃`, so the correspondence is only approximate.
* Wave-packet spreading `σ(t) = σ₀ √(1 + (ħt/2mσ₀²)²)` doubles at `t = 2√3 mσ₀²/ħ`.
* A 1 kg, 1 rad/s oscillator with 1 m amplitude has quantum number about `4.7 × 10³³`.
* Relativity: for a car (30 m/s), `(v/c)² = 10⁻¹⁴`.
-/

namespace WikiPhysics.ClassicalLimit
open WikiPhysics

/-- `ħ = h/(2π)`. -/
noncomputable def hbar : ℝ := h / (2 * Real.pi)

theorem hbar_bounds : 1.0545e-34 < hbar ∧ hbar < 1.0546e-34 := by
  unfold hbar h
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hpos : 0 < 2 * Real.pi := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

/-- Baseball (0.145 kg) localized to 1 μm: `Δv ≥ ħ/(2mΔx) < 3.7 × 10⁻²⁸ m/s`. -/
theorem baseball : hbar / (2 * 0.145 * 1e-6) < 3.7e-28 := by
  obtain ⟨_, b⟩ := hbar_bounds
  rw [div_lt_iff₀ (by norm_num)]; nlinarith

/-- Electron localized to 0.1 nm: `Δv ≥ ħ/(2 m_e Δx) > 5.7 × 10⁵ m/s`. -/
theorem electron : 5.7e5 < hbar / (2 * m_e * 1e-10) := by
  obtain ⟨a, _⟩ := hbar_bounds
  obtain ⟨c, d⟩ := m_e_bar
  have hpos : 0 < 2 * m_e * 1e-10 := by nlinarith
  rw [lt_div_iff₀ hpos]; nlinarith

/-- Ehrenfest, quadratic potential: the mean force `⟨−k x⟩` equals the force at the mean. -/
theorem ehrenfest_linear (k : ℝ) (p x : Fin 3 → ℝ) :
    ∑ i, p i * (-k * x i) = -k * ∑ i, p i * x i := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => ?_); ring

/-- Cubic force: with mean `μ`, variance `σ²` and third central moment `κ₃`,
`⟨x³⟩ = μ³ + 3μσ² + κ₃` — not `μ³`. Written for the deviation `y = x − μ`. -/
theorem cubic_moment (μ y : ℝ) : (μ + y) ^ 3 = μ ^ 3 + 3 * μ ^ 2 * y + 3 * μ * y ^ 2 + y ^ 3 := by ring

/-- Spreading: `σ(t)² = σ₀² (1 + (ħt/2mσ₀²)²)` equals `(2σ₀)²` when `ħt/(2mσ₀²) = √3`. -/
theorem doubling (σ0 : ℝ) : σ0 ^ 2 * (1 + Real.sqrt 3 ^ 2) = (2 * σ0) ^ 2 := by
  rw [Real.sq_sqrt (by norm_num)]; ring

/-- Doubling time `2√3 mσ₀²/ħ`: electron (σ₀ = 0.1 nm) under 3.1 × 10⁻¹⁶ s;
1 μg grain (σ₀ = 1 μm) over 3 × 10¹³ s (a million years). -/
theorem doubling_times :
    (2 * 1.7321 * 9.1094e-31 * (1e-10) ^ 2 / 1.0545e-34 : ℝ) < 3.1e-16 ∧
    (3e13 : ℝ) < 2 * 1.732 * 1e-9 * (1e-6) ^ 2 / 1.0546e-34 := by
  constructor <;> norm_num

/-- Macroscopic oscillator: `E = ½ m ω² A² = 0.5 J`, `n ≈ E/(ħω)` between 4.7 and 4.8 × 10³³. -/
theorem macro_n : 4.7e33 < 0.5 / hbar ∧ 0.5 / hbar < 4.8e33 := by
  obtain ⟨a, b⟩ := hbar_bounds
  have hpos : 0 < hbar := by linarith
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

/-- Relativity at highway speed: `(30/c)² ≈ 10⁻¹⁴`. -/
theorem car_beta : 1.0e-14 < (30 / c) ^ 2 ∧ (30 / c) ^ 2 < 1.002e-14 := by
  unfold c; constructor <;> norm_num

end WikiPhysics.ClassicalLimit
