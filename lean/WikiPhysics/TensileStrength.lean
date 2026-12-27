import Mathlib

/-!
# Ultimate tensile strength — חוזק מתיחה

* `considere`: the derivative of σ(ε)·e^{−ε} is e^{−ε}(σ′ − σ), so a maximum needs σ′ = σ.
* `power_law_maximum`: for σ = K εⁿ the logarithm n·ln ε − ε has derivative n/ε − 1, zero exactly at ε = n.
* `uts_fourth_power`: with n = 1/4, UTS⁴ = K⁴/(4e); for K = 530 MPa it lies between 291⁴ and 293⁴.
* `rod_example`, `cable_example`, `breaking_length`: the engineering examples.
* `ideal_strength`: from the two conditions of the sinusoidal model, σ² = Eγ/a₀; `iron_ideal`.
* `griffith_condition`, `griffith_glass`: the stationary crack and the 1 µm number.

One experimental input, as two axioms: graphene, σ = 130 ± 10 GPa and E = 1000 ± 100 GPa (Lee et al. 2008,
published bars, quoted from memory; the abstract gives the central values). `graphene_near_ideal`:
σ/E is above 0.1, and `graphene_not_steel_like` excludes the ratio 0.0025 of structural steel.
-/

namespace WikiPhysics.TensileStrength

noncomputable section

open Real

theorem considere (s : ℝ → ℝ) (s' x : ℝ) (h : HasDerivAt s s' x) :
    HasDerivAt (fun t => s t * Real.exp (-t)) (Real.exp (-x) * (s' - s x)) x := by
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
    have h0 := (hasDerivAt_id' x).neg.exp
    have e : -Real.exp (-x) = Real.exp (-x) * -1 := by ring
    rw [e]
    exact h0
  have h2 := h.mul h1
  have e : Real.exp (-x) * (s' - s x) = s' * Real.exp (-x) + s x * -Real.exp (-x) := by ring
  rw [e]
  exact h2

theorem power_law_maximum (n x : ℝ) (hx : 0 < x) : n / x - 1 = 0 ↔ x = n := by
  rw [sub_eq_zero, div_eq_one_iff_eq hx.ne']
  exact eq_comm

theorem uts_fourth_power :
    (291 : ℝ) ^ 4 < 530 ^ 4 / (4 * Real.exp 1) ∧ 530 ^ 4 / (4 * Real.exp 1) < (293 : ℝ) ^ 4 := by
  have a := Real.exp_one_gt_d9
  have b := Real.exp_one_lt_d9
  have p : (0 : ℝ) < 4 * Real.exp 1 := by positivity
  constructor
  · rw [lt_div_iff₀ p]; linarith
  · rw [div_lt_iff₀ p]; linarith

theorem rod_example :
    (420 : ℝ) < 33000 / (π * 5 ^ 2) ∧ 33000 / (π * 5 ^ 2) < 421 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have p : (0 : ℝ) < π * 5 ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ p]; linarith
  · rw [div_lt_iff₀ p]; linarith

theorem cable_example :
    (2000 : ℝ) * 9.81 / (1500 / 5) = 65.4 ∧ (65.4 : ℝ) < π * (9.2 / 2) ^ 2 ∧ π * (9.2 / 2) ^ 2 < 66.6 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  refine ⟨by norm_num, by nlinarith, by nlinarith⟩

theorem breaking_length :
    (5.2e3 : ℝ) < 400e6 / (7800 * 9.81) ∧ 400e6 / (7800 * 9.81) < (5.3e3 : ℝ) ∧
      (212e3 : ℝ) < 3e9 / (1440 * 9.81) ∧ 3e9 / (1440 * 9.81) < (213e3 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- slope condition s·2π/l = E/a and work condition s·l/π = 2g give s² = E g/a -/
theorem ideal_strength (s l E a g : ℝ) (hl : l ≠ 0)
    (h1 : s * (2 * π / l) = E / a) (h2 : s * l / π = 2 * g) : s ^ 2 = E * g / a := by
  have hp : π ≠ 0 := Real.pi_ne_zero
  have h : (s * (2 * π / l)) * (s * l / π) = 2 * s ^ 2 := by
    first | (field_simp; ring) | field_simp
  rw [h1, h2] at h
  have e : E * g / a = E / a * g := by ring
  rw [e]; linarith

theorem iron_ideal :
    (40.9e9 : ℝ) < Real.sqrt (210e9 * 2 / 0.25e-9) ∧ Real.sqrt (210e9 * 2 / 0.25e-9) < 41e9 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- 4γ = 2πaσ²/E is the same as σ² = 2Eγ/(πa) -/
theorem griffith_condition (s E g a : ℝ) (hE : E ≠ 0) (ha : a ≠ 0) :
    4 * g - 2 * π * a * s ^ 2 / E = 0 ↔ s ^ 2 = 2 * E * g / (π * a) := by
  have hp : π ≠ 0 := Real.pi_ne_zero
  have hpa : π * a ≠ 0 := mul_ne_zero hp ha
  rw [sub_eq_zero, eq_div_iff hE, eq_div_iff hpa]
  constructor <;> intro h <;> linarith

theorem griffith_glass :
    (211e6 : ℝ) ^ 2 < 2 * 70e9 * 1 / (π * 1e-6) ∧ 2 * 70e9 * 1 / (π * 1e-6) < (211.2e6 : ℝ) ^ 2 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have p : (0 : ℝ) < π * 1e-6 := by positivity
  constructor
  · rw [lt_div_iff₀ p]; nlinarith
  · rw [div_lt_iff₀ p]; nlinarith

/-- graphene strength and Young's modulus in GPa -/
axiom sG : ℝ
axiom EG : ℝ
axiom sG_bar : |sG - 130| ≤ 10
axiom EG_bar : |EG - 1000| ≤ 100

theorem graphene_near_ideal : 0.1 < sG / EG ∧ sG / EG < 0.16 := by
  have a := abs_le.mp sG_bar
  have b := abs_le.mp EG_bar
  have p : (0 : ℝ) < EG := by linarith [b.1]
  constructor
  · rw [lt_div_iff₀ p]; linarith [a.1, b.2]
  · rw [div_lt_iff₀ p]; linarith [a.2, b.1]

theorem graphene_not_steel_like : sG / EG ≠ 0.0025 := by
  intro h
  have := graphene_near_ideal.1
  rw [h] at this
  norm_num at this

end

end WikiPhysics.TensileStrength
