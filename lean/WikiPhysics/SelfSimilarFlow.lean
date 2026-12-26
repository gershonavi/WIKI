import WikiPhysics.Basic

/-!
# Self-similar flow (זרימה בעלת דמיון עצמי)

**No experimental axiom.** The examples are exact similarity solutions and
order-of-magnitude estimates; the Trinity estimate (≈ 15 kt from a photograph reading)
is deliberately *not* turned into a "within error bar" claim, because the Taylor–Sedov
energy is known to fall below the true yield (part of the energy leaves as radiation).
Proved here:
* the exponents of `R = E^a ρ^b t^c` are forced: `a = 1/5, b = -1/5, c = 2/5`;
* `F' = C e^{-η²}` solves `(F')' = -2η F'` (the Stokes ODE `F'' + 2ηF' = 0`), via `HasDerivAt`;
* inverting `R⁵ = ξ⁵ E t²/ρ` gives `E = ρ R⁵/(ξ⁵ t²)`;
* the numbers: the Trinity reading gives between 14.5 and 15.5 kt; the Blasius thickness
  at Re = 3.33 × 10⁵ is between 4.3 and 4.4 mm.
-/

namespace WikiPhysics.SelfSimilarFlow

theorem blast_exponents (a b c : ℝ) (hkg : a + b = 0) (hm : 2 * a - 3 * b = 1)
    (hs : -2 * a + c = 0) : a = 1 / 5 ∧ b = -1 / 5 ∧ c = 2 / 5 := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem stokes_ode (C η : ℝ) :
    HasDerivAt (fun s => C * Real.exp (-(s ^ 2))) (-2 * η * (C * Real.exp (-(η ^ 2)))) η := by
  have h := ((hasDerivAt_pow 2 η).neg.exp).const_mul C
  convert h using 1
  first
  | (simp only [Pi.neg_apply]; ring)
  | (simp only [Pi.neg_apply, Nat.cast_ofNat]; ring)
  | (simp; ring)
  | simp

theorem energy_inversion (R ξ E t ρ : ℝ) (hξ : ξ ≠ 0) (ht : t ≠ 0) (hρ : ρ ≠ 0)
    (hR : R ^ 5 = ξ ^ 5 * E * t ^ 2 / ρ) : E = ρ * R ^ 5 / (ξ ^ 5 * t ^ 2) := by
  rw [hR]
  first
  | (field_simp; ring)
  | field_simp

theorem trinity_estimate :
    (14.5:ℝ) < 1.25 * 130 ^ 5 / (1.033 ^ 5 * 0.025 ^ 2) / 4.184e12 ∧
    (1.25:ℝ) * 130 ^ 5 / (1.033 ^ 5 * 0.025 ^ 2) / 4.184e12 < 15.5 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num), lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num), div_lt_iff₀ (by norm_num)]; norm_num

theorem blasius_thickness :
    (4.3e-3:ℝ) < 5 * 0.5 / Real.sqrt (10 * 0.5 / 1.5e-5) ∧
    5 * 0.5 / Real.sqrt (10 * 0.5 / 1.5e-5) < (4.4e-3:ℝ) := by
  have h1 : (569:ℝ) < Real.sqrt (10 * 0.5 / 1.5e-5) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt (10 * 0.5 / 1.5e-5) < (581:ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpos : (0:ℝ) < Real.sqrt (10 * 0.5 / 1.5e-5) := by linarith
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

end WikiPhysics.SelfSimilarFlow
