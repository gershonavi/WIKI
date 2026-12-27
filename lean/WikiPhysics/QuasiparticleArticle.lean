import Mathlib

/-!
# Quasiparticle — קוואזי-חלקיק

* `normal_modes`: adding and subtracting the two pendulum equations decouples them.
* `band_mass`: d²/dk²(−2t·cos ka) = 2ta²·cos ka (two derivative statements), `band_mass_example`:
  0.0762/(2·1·0.3²) is between 0.423 and 0.424.
* `copper_mass_outside_free`: the measured electronic heat-capacity coefficient of copper,
  0.695 ± 0.010 mJ/(mol K²), excludes the free-electron value (π²/2)R/T_F with T_F = 81 700 K, and the ratio
  is between 1.35 and 1.41. The central value is the textbook one; the bar 0.010 is ours.
* `mixing`: E = (E₁+E₂)/2 ± s with s² = ((E₁−E₂)/2)² + g² solves (E₁−E)(E₂−E) = g²;
  `mixing_gap`: the splitting 2s is never below 2|g|; `mixing_example`: √50 is between 7.07 and 7.08.
* `bogoliubov`: with E₁ = ξ, E₂ = −ξ, g = Δ the equation is E² = ξ² + Δ², and E ≥ |Δ|.
* `cyclotron`: 28.0/0.067 is between 417 and 418.
Not checked: the lifetime estimate ε²/E_F, the screening length, and the phonon term (computed numerically).
-/

namespace WikiPhysics.QuasiparticleArticle

noncomputable section

open Real

theorem normal_modes (w k x1 x2 a1 a2 : ℝ) (h1 : a1 = -w * x1 - k * (x1 - x2))
    (h2 : a2 = -w * x2 - k * (x2 - x1)) :
    a1 + a2 = -w * (x1 + x2) ∧ a1 - a2 = -(w + 2 * k) * (x1 - x2) := by
  constructor <;> rw [h1, h2] <;> ring

theorem band_velocity (t a k : ℝ) :
    HasDerivAt (fun k => -2 * t * Real.cos (a * k)) (2 * t * a * Real.sin (a * k)) k := by
  have h1 : HasDerivAt (fun k : ℝ => a * k) a k := by
    simpa using (hasDerivAt_id k).const_mul a
  have h2 := (h1.cos).const_mul (-2 * t)
  convert h2 using 1; ring

theorem band_mass (t a k : ℝ) :
    HasDerivAt (fun k => 2 * t * a * Real.sin (a * k)) (2 * t * a ^ 2 * Real.cos (a * k)) k := by
  have h1 : HasDerivAt (fun k : ℝ => a * k) a k := by
    simpa using (hasDerivAt_id k).const_mul a
  have h2 := (h1.sin).const_mul (2 * t * a)
  convert h2 using 1; ring

theorem band_mass_example :
    (0.423 : ℝ) < 0.0762 / (2 * 1 * 0.3 ^ 2) ∧ 0.0762 / (2 * 1 * 0.3 ^ 2) < (0.424 : ℝ) := by
  constructor <;> norm_num

/-- Electronic heat-capacity coefficient of copper, mJ/(mol K²). -/
axiom gammaCu : ℝ
axiom gammaCu_bar : 0.695 - 0.010 ≤ gammaCu ∧ gammaCu ≤ 0.695 + 0.010

/-- Free-electron value (π²/2)·R/T_F in mJ/(mol K²). -/
def gammaFree : ℝ := π ^ 2 / 2 * 8314.462618 / 81700

lemma gammaFree_bounds : 0.502 < gammaFree ∧ gammaFree < 0.5023 := by
  have p1 : (3.1415 : ℝ) < π := by have := Real.pi_gt_d4; linarith
  have p2 : π < 3.1416 := Real.pi_lt_d4
  have q1 : (9.869 : ℝ) < π ^ 2 := by nlinarith
  have q2 : π ^ 2 < (9.870 : ℝ) := by nlinarith
  unfold gammaFree
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

theorem copper_mass_outside_free :
    gammaFree < 0.695 - 0.010 ∧ 1.35 < gammaCu / gammaFree ∧ gammaCu / gammaFree < 1.41 := by
  obtain ⟨a, b⟩ := gammaFree_bounds
  obtain ⟨c, d⟩ := gammaCu_bar
  have hp : 0 < gammaFree := by linarith
  refine ⟨by linarith, ?_, ?_⟩
  · rw [lt_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; linarith

theorem mixing (E1 E2 g s : ℝ) (hs : s ^ 2 = ((E1 - E2) / 2) ^ 2 + g ^ 2) :
    (E1 - ((E1 + E2) / 2 + s)) * (E2 - ((E1 + E2) / 2 + s)) = g ^ 2 ∧
      (E1 - ((E1 + E2) / 2 - s)) * (E2 - ((E1 + E2) / 2 - s)) = g ^ 2 := by
  constructor
  · have : (E1 - ((E1 + E2) / 2 + s)) * (E2 - ((E1 + E2) / 2 + s)) = s ^ 2 - ((E1 - E2) / 2) ^ 2 := by ring
    rw [this, hs]; ring
  · have : (E1 - ((E1 + E2) / 2 - s)) * (E2 - ((E1 + E2) / 2 - s)) = s ^ 2 - ((E1 - E2) / 2) ^ 2 := by ring
    rw [this, hs]; ring

theorem mixing_gap (E1 E2 g : ℝ) :
    2 * |g| ≤ 2 * Real.sqrt (((E1 - E2) / 2) ^ 2 + g ^ 2) := by
  have : |g| ≤ Real.sqrt (((E1 - E2) / 2) ^ 2 + g ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]; nlinarith [sq_nonneg ((E1 - E2) / 2)]
  linarith

theorem mixing_example : (7.07 : ℝ) < Real.sqrt 50 ∧ Real.sqrt 50 < 7.08 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem bogoliubov (x D : ℝ) :
    (x - Real.sqrt (x ^ 2 + D ^ 2)) * (-x - Real.sqrt (x ^ 2 + D ^ 2)) = D ^ 2 ∧
      |D| ≤ Real.sqrt (x ^ 2 + D ^ 2) := by
  have h : Real.sqrt (x ^ 2 + D ^ 2) ^ 2 = x ^ 2 + D ^ 2 := Real.sq_sqrt (by positivity)
  constructor
  · nlinarith
  · apply Real.le_sqrt_of_sq_le
    rw [sq_abs]; nlinarith [sq_nonneg x]

theorem cyclotron : (417 : ℝ) < 28.0 / 0.067 ∧ 28.0 / 0.067 < (418 : ℝ) := by
  constructor <;> norm_num

end

end WikiPhysics.QuasiparticleArticle
