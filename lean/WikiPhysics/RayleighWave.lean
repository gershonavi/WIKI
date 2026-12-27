import WikiPhysics.Basic

/-!
# Rayleigh wave (גל ריילי)

* Elimination of the two amplitudes: the boundary conditions give `(s² + k²)² = 4k²qs`.
* Squaring gives the cubic `x³ − 8x² + (24 − 16κ)x − 16(1 − κ) = 0`.
* **Existence**: for `κ < 1` the cubic has a root in `(0, 1)` (intermediate value theorem).
* The Poisson solid: `x = 2 − 2/√3` is a root of the cubic, and `0.9193² < x < 0.9195²`.
* Steel: with `c_S = 3230`, `c_P = 5940 m/s` the cubic has a root with `0.9257 < c/c_S < 0.9260`.
* Worked numbers: arrival times, surface ellipticity, group velocity, SAW finger width.

**Experimental axiom**: the Rayleigh speed of steel, 2990 ± 50 m/s (value from memory, bar **ours**,
covering the spread between steels). `steel_within_error_bar` proves that the computed speed
`√x · 3230` lies in the bar. Not checked: the potentials and the stress formulas themselves, the
Miller–Pursey energy partition (quoted), the orbit direction.
-/

namespace WikiPhysics.RayleighWave

open Real Set

noncomputable section

/-- eliminating `B = −2kq A/(s²+k²)` (phases absorbed) from the normal-stress condition -/
theorem eliminate (k q s A B : ℝ) (hA : A ≠ 0)
    (h1 : 2 * k * q * A = (s ^ 2 + k ^ 2) * B) (h2 : (s ^ 2 + k ^ 2) * A = 2 * k * s * B) :
    (s ^ 2 + k ^ 2) ^ 2 = 4 * k ^ 2 * q * s := by
  have : (s ^ 2 + k ^ 2) ^ 2 * A = 4 * k ^ 2 * q * s * A := by
    calc (s ^ 2 + k ^ 2) ^ 2 * A = (s ^ 2 + k ^ 2) * ((s ^ 2 + k ^ 2) * A) := by ring
      _ = 2 * k * s * ((s ^ 2 + k ^ 2) * B) := by rw [h2]; ring
      _ = 4 * k ^ 2 * q * s * A := by rw [← h1]; ring
  exact mul_right_cancel₀ hA this

def cubic (κ x : ℝ) : ℝ := x ^ 3 - 8 * x ^ 2 + (24 - 16 * κ) * x - 16 * (1 - κ)

theorem squared (κ x : ℝ) :
    (2 - x) ^ 4 - 16 * (1 - x) * (1 - κ * x) = x * cubic κ x := by unfold cubic; ring

theorem cubic_cont (κ : ℝ) : Continuous (cubic κ) := by unfold cubic; fun_prop

/-- a Rayleigh wave exists in every isotropic solid -/
theorem root_exists (κ : ℝ) (h : κ < 1) : ∃ x ∈ Ioo (0 : ℝ) 1, cubic κ x = 0 := by
  have h0 : cubic κ 0 < 0 := by unfold cubic; linarith
  have h1 : 0 < cubic κ 1 := by unfold cubic; linarith
  have := intermediate_value_Ioo (zero_le_one' ℝ) (cubic_cont κ).continuousOn
  obtain ⟨x, hx, hx'⟩ := this ⟨h0, h1⟩
  exact ⟨x, hx, hx'⟩

/-! ## Poisson solid -/

theorem poisson_factor (x : ℝ) : cubic (1 / 3) x = (x - 4) * (x ^ 2 - 4 * x + 8 / 3) := by
  unfold cubic; ring

theorem poisson_root : cubic (1 / 3) (2 - 2 * √3 / 3) = 0 := by
  have h : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  rw [poisson_factor]
  have : (2 - 2 * √3 / 3) ^ 2 - 4 * (2 - 2 * √3 / 3) + 8 / 3 = 0 := by nlinarith
  rw [this, mul_zero]

theorem poisson_speed : (0.9193 : ℝ) ^ 2 < 2 - 2 * √3 / 3 ∧ 2 - 2 * √3 / 3 < (0.9195 : ℝ) ^ 2 := by
  have a : (1.7320 : ℝ) < √3 := by apply Real.lt_sqrt_of_sq_lt; norm_num
  have b : √3 < (1.7321 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  generalize √3 = t at a b ⊢
  constructor <;> norm_num at a b ⊢ <;> linarith

/-! ## Steel -/

def κsteel : ℝ := 3230 ^ 2 / 5940 ^ 2

theorem steel_root : ∃ x ∈ Ioo ((0.9257 : ℝ) ^ 2) (0.9260 ^ 2), cubic κsteel x = 0 := by
  have h0 : cubic κsteel (0.9257 ^ 2) < 0 := by unfold cubic κsteel; norm_num
  have h1 : 0 < cubic κsteel (0.9260 ^ 2) := by unfold cubic κsteel; norm_num
  have := intermediate_value_Ioo (by norm_num : (0.9257 : ℝ) ^ 2 ≤ 0.9260 ^ 2)
    (cubic_cont κsteel).continuousOn
  obtain ⟨x, hx, hx'⟩ := this ⟨h0, h1⟩
  exact ⟨x, hx, hx'⟩

axiom c_steel : ℝ
axiom c_steel_bar : (pm 2990 50).mem c_steel

theorem steel_within_error_bar :
    ∃ x, cubic κsteel x = 0 ∧ (pm 2990 50).mem (3230 * √x) := by
  obtain ⟨x, ⟨h1, h2⟩, h3⟩ := steel_root
  refine ⟨x, h3, ?_, ?_⟩
  · have : (0.9257 : ℝ) < √x := Real.lt_sqrt_of_sq_lt h1
    show (2990 : ℝ) - 50 ≤ _
    norm_num at this ⊢; linarith
  · have : √x < (0.9260 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; exact h2
    show _ ≤ (2990 : ℝ) + 50
    norm_num at this ⊢; linarith

/-! ## Worked numbers -/

theorem arrivals : |(1000 : ℝ) / 5.89 - 170| < 1 ∧ |(1000 : ℝ) / 3.4 - 294| < 1 ∧
    |(1000 : ℝ) / 3.13 - 320| < 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> (rw [abs_lt]; constructor <;> norm_num)
theorem ellipticity : |(0.8475 * (1.7321 - 1)) / (1 - (0.5773 : ℝ)) - 1.468| < 0.001 := by
  rw [abs_lt]; constructor <;> norm_num
theorem reversal_depth : |(0.5493 : ℝ) / 0.4542 / (2 * 3.1416) - 0.1925| < 0.0005 := by
  rw [abs_lt]; constructor <;> norm_num
theorem group_velocity : (250 : ℝ) - 15 * ((300 - 200) / (25 - 5)) = 175 := by norm_num
theorem saw_finger : |(3158 : ℝ) / 433.9e6 / 4 - 1.82e-6| < 0.01e-6 := by
  rw [abs_lt]; constructor <;> norm_num
theorem viktorov_quarter : |(0.862 + 1.14 * (0.25 : ℝ)) / (1 + 0.25) - 0.9176| < 1e-6 := by
  rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.RayleighWave
