import WikiPhysics.Basic

/-!
# Conservation of energy — שימור האנרגיה

Checks of the derivations and worked numbers in the article.

* `free_fall_energy`: for `x(t) = h − g t²/2`, `v(t) = −g t`, the sum `½ m v² + m g x` equals
  `m g h` at every time (exact algebra).
* `free_fall_speed`: from a height of 5 m with `g = 9.81 m/s²`, `v² = 2gh = 98.1`, and
  `9.90² < 98.1 < 9.91²`, so the landing speed is 9.90–9.91 m/s.
* `oscillator_energy`: for `x = A cos ωt`, `v = −Aω sin ωt` and `k = mω²`, `½ m v² + ½ k x² = ½ k A²`
  at every time (uses `sin² + cos² = 1`). `oscillator_example`: `m = 0.5 kg`, `k = 200 N/m`,
  `A = 0.1 m` gives `E = 1 J` and peak speed 2 m/s.
* `hamilton_energy_rate`: for `H = p²/(2m) + V(q)` along Hamilton's equations
  `q̇ = p/m`, `ṗ = −V′(q)`, the chain-rule expression for `dH/dt` vanishes identically.
* `joule_example`: 20 drops of 10 kg through 2 m into 1 kg of water (c = 4186 J/(kg K))
  give ΔT between 0.937 and 0.938 K.
* `first_law_example`: Q = 500 J, W = PΔV = 10⁵ Pa × 2·10⁻³ m³ = 200 J, so ΔU = 300 J.
* `inelastic_mass`: two 1 kg balls at 3 m/s that stick together lose 9 J of kinetic energy; the
  rest mass of the merged ball rises by 9 J / c² between 1.001·10⁻¹⁶ and 1.002·10⁻¹⁶ kg.
* **Experimental axiom** `joule_1850`: Joule's 1850 mechanical equivalent of heat, ≈ 772.7 ft·lbf
  per Btu ≈ 4.159 J/cal. The value is from memory (it is not on the English page) and the bar
  [4.15, 4.17] J/cal is **ours**. `joule_within_one_percent`: the modern 15 °C calorie, 4.1855 J,
  lies within 1% of any value in that bar.
-/

namespace WikiPhysics.ConservationOfEnergy

noncomputable section

theorem free_fall_energy (m g h t : ℝ) :
    1 / 2 * m * (-g * t) ^ 2 + m * g * (h - g * t ^ 2 / 2) = m * g * h := by ring

theorem free_fall_speed : 2 * (9.81 : ℝ) * 5 = 98.1 ∧ (9.90 : ℝ) ^ 2 < 98.1 ∧ (98.1 : ℝ) < 9.91 ^ 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem oscillator_energy (m ω A t : ℝ) :
    1 / 2 * m * (-A * ω * Real.sin (ω * t)) ^ 2 + 1 / 2 * (m * ω ^ 2) * (A * Real.cos (ω * t)) ^ 2
      = 1 / 2 * (m * ω ^ 2) * A ^ 2 := by
  have h := Real.sin_sq_add_cos_sq (ω * t)
  have : 1 / 2 * m * (-A * ω * Real.sin (ω * t)) ^ 2 + 1 / 2 * (m * ω ^ 2) * (A * Real.cos (ω * t)) ^ 2
      = 1 / 2 * (m * ω ^ 2) * A ^ 2 * (Real.sin (ω * t) ^ 2 + Real.cos (ω * t) ^ 2) := by ring
  rw [this, h, mul_one]

theorem oscillator_example :
    1 / 2 * (200 : ℝ) * 0.1 ^ 2 = 1 ∧ (200 : ℝ) / 0.5 = 20 ^ 2 ∧ (0.1 : ℝ) * 20 = 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- dH/dt = (∂H/∂p) ṗ + (∂H/∂q) q̇ with ∂H/∂p = p/m, ∂H/∂q = V′, q̇ = p/m, ṗ = −V′. -/
theorem hamilton_energy_rate (m p dV : ℝ) : p / m * (-dV) + dV * (p / m) = 0 := by ring

theorem joule_example :
    (0.937 : ℝ) < 20 * 10 * 9.81 * 2 / (4186 * 1) ∧ 20 * 10 * 9.81 * 2 / (4186 * 1) < (0.938 : ℝ) := by
  constructor <;> norm_num

theorem first_law_example : (500 : ℝ) - 1e5 * 2e-3 = 300 := by norm_num

theorem inelastic_mass :
    2 * (1 / 2 * 1 * (3 : ℝ) ^ 2) = 9 ∧
    (1.001e-16 : ℝ) < 9 / 299792458 ^ 2 ∧ 9 / (299792458 : ℝ) ^ 2 < 1.002e-16 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Joule (1850), mechanical equivalent of heat in J/cal (value from memory; bar ours). -/
axiom joule_1850 : ℝ
axiom joule_1850_bar : (4.15 : ℝ) ≤ joule_1850 ∧ joule_1850 ≤ 4.17

theorem joule_within_one_percent : |(4.1855 : ℝ) - joule_1850| < 0.01 * 4.1855 := by
  have h := joule_1850_bar
  rw [abs_lt]; constructor <;> linarith [h.1, h.2]

end

end WikiPhysics.ConservationOfEnergy
