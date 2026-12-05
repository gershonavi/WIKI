import WikiPhysics.Basic

/-!
# Magnetic semiconductor (מוליך-למחצה מגנטי)

* Spin polarization P = (n↑ − n↓)/(n↑ + n↓) lies in [−1, 1]; a half-metal has P = 1.
* Jullière: TMR = 2P₁P₂/(1 − P₁P₂); P = 0.5 gives 2/3, P = 0.9 gives about 8.5.
* Zener mean-field scaling T_C ∝ x p^{1/3}: doubling x doubles T_C; multiplying p by 8
  doubles T_C.
* Mn density in Ga₀.₉₅Mn₀.₀₅As: 4 cations per cubic cell of 5.6533 Å → about 1.1×10²¹ cm⁻³;
  with p = 3.5×10²⁰ cm⁻³ there are about 0.3 holes per Mn (strong compensation).
-/

namespace WikiPhysics.MagneticSemiconductor

noncomputable def polarization (nu nd : ℝ) : ℝ := (nu - nd) / (nu + nd)

theorem polarization_le_one (nu nd : ℝ) (hu : 0 ≤ nu) (hd : 0 ≤ nd) (h : 0 < nu + nd) :
    polarization nu nd ≤ 1 := by
  unfold polarization; rw [div_le_one h]; linarith

theorem half_metal (nu : ℝ) (hu : 0 < nu) : polarization nu 0 = 1 := by
  unfold polarization; simp [hu.ne']

noncomputable def tmr (P₁ P₂ : ℝ) : ℝ := 2 * P₁ * P₂ / (1 - P₁ * P₂)

theorem tmr_iron : tmr 0.5 0.5 = 2 / 3 := by unfold tmr; norm_num
theorem tmr_090 : 8.5 < tmr 0.9 0.9 ∧ tmr 0.9 0.9 < 8.6 := by
  unfold tmr; constructor <;> norm_num

/-- T_C ∝ x p^{1/3}: scaling p by 8 doubles the Curie temperature. -/
theorem zener_scaling (C x p : ℝ) (hp : 0 ≤ p) :
    C * x * (8 * p) ^ ((1 : ℝ) / 3) = 2 * (C * x * p ^ ((1 : ℝ) / 3)) := by
  rw [Real.mul_rpow (by norm_num) hp]
  have : (8 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [this]; ring

/-- Cation density of GaAs: 4 / (5.6533×10⁻⁸ cm)³. -/
noncomputable def nCation : ℝ := 4 / (5.6533e-8) ^ 3

theorem nCation_bounds : 2.2e22 < nCation ∧ nCation < 2.22e22 := by
  unfold nCation; constructor <;> norm_num

/-- Holes per Mn at x = 5 %, p = 3.5×10²⁰: between 0.3 and 0.33. -/
theorem holes_per_Mn : 0.3 < 3.5e20 / (0.05 * nCation) ∧ 3.5e20 / (0.05 * nCation) < 0.33 := by
  unfold nCation; constructor <;> norm_num

end WikiPhysics.MagneticSemiconductor
