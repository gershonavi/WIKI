import WikiPhysics.Basic

/-!
# Eugen Goldstein — canal rays, the proton and the Ives–Stilwell test

* Experimental axiom: Ives–Stilwell-type measurement with ⁷Li⁺ ions at β = 0.338 (Botermann et al.,
  Phys. Rev. Lett. 113, 120405 (2014)): γ√(1 − β²) − 1 ∈ [−2.3 × 10⁻⁹, 2.3 × 10⁻⁹].
* Theory: special relativity, γ√(1 − β²) = 1 exactly — inside.
* Excluded: classical Doppler without time dilation (√(1 − 0.338²) − 1 = −0.059).
* Worked identities: the midpoint of the forward and backward Doppler lines is γλ₀, the product
  ν_a ν_p = ν₀²/(γ²(1 − β²)), canal-ray speed √(2qV/m), the proton/electron mass ratio, the 6 pm shift.
-/

namespace WikiPhysics.EugenGoldstein

axiom dev : ℝ
axiom dev_measured : (pm 0 2.3e-9).mem dev

theorem time_dilation_within_error_bar (β : ℝ) (hb : β ^ 2 < 1) :
    (pm 0 2.3e-9).mem (1 / Real.sqrt (1 - β ^ 2) * Real.sqrt (1 - β ^ 2) - 1) := by
  have hs : 0 < Real.sqrt (1 - β ^ 2) := Real.sqrt_pos.mpr (by linarith)
  rw [one_div, inv_mul_cancel₀ (ne_of_gt hs)]
  constructor <;> norm_num

theorem no_time_dilation_excluded : ¬ (pm 0 2.3e-9).mem (Real.sqrt (1 - 0.338 ^ 2) - 1) := by
  rintro ⟨_, h2⟩
  change _ ≤ (0:ℝ) + 2.3e-9 at h2
  have : Real.sqrt (1 - 0.338 ^ 2) < 0.95 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h3 : (0:ℝ) - 2.3e-9 ≤ Real.sqrt (1 - 0.338 ^ 2) - 1 := by linarith
  linarith

/-- Midpoint of λ₀γ(1 − β) and λ₀γ(1 + β) is γλ₀: the first-order shift cancels. -/
theorem midpoint (l g b : ℝ) : (l * g * (1 - b) + l * g * (1 + b)) / 2 = g * l := by ring

/-- Product of the two resonance frequencies: ν₀/(γ(1+β)) · ν₀/(γ(1−β)) = ν₀²/(γ²(1−β²)). -/
theorem product (n g b : ℝ) (hg : g ≠ 0) (h1 : 1 + b ≠ 0) (h2 : 1 - b ≠ 0) :
    n / (g * (1 + b)) * (n / (g * (1 - b))) = n ^ 2 / (g ^ 2 * (1 - b ^ 2)) := by
  have : (1 - b ^ 2) = (1 + b) * (1 - b) := by ring
  rw [this]; field_simp

/-- Proton e/m and the mass ratio. -/
theorem proton : (9.578e7 : ℝ) < 1.602176634e-19 / 1.67262192595e-27 ∧
    (1.602176634e-19 / 1.67262192595e-27 : ℝ) < 9.579e7 ∧
    (1836.15 : ℝ) < 1.67262192595e-27 / 9.1093837139e-31 ∧ (1.67262192595e-27 / 9.1093837139e-31 : ℝ) < 1836.16 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Ives–Stilwell second-order shift for Hβ at β = 0.005: λ₀β²/2 ≈ 6.08 pm. -/
theorem second_order_shift : (486.13 : ℝ) * 0.005 ^ 2 / 2 * 1000 = 6.076625 := by norm_num

/-- Canal-ray proton after 10 kV: v² = 2 (e/m) V ∈ (1.383 × 10⁶, 1.385 × 10⁶)². -/
theorem canal_speed : (1.383e6 : ℝ) ^ 2 < 2 * 9.5788e7 * 1e4 ∧ 2 * 9.5788e7 * 1e4 < (1.385e6 : ℝ) ^ 2 := by
  constructor <;> norm_num

end WikiPhysics.EugenGoldstein
