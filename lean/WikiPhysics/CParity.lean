import WikiPhysics.Basic

/-!
# C parity (זוגיות C)

Experimental axioms (published bars):
* `BR3` — branching ratio of the C-violating decay `π⁰ → 3γ`. PDG: `< 3.1 × 10⁻⁸`
  (90 % CL, McDonough et al. 1988). The bar is `[0, 3.1e-8]`.
* `Gp` — decay rate of para-positronium (`¹S₀ → 2γ`), Al-Ramadhan & Gidley (1994):
  `7990.9 ± 1.7 μs⁻¹`, written in `s⁻¹`.

Theory:
* C conservation forbids `π⁰ → 3γ`: predicted branching ratio 0, inside the bar; a
  C-violating amplitude of electromagnetic size (`BR ~ α/π ≈ 2.3 × 10⁻³`) is excluded.
* Selection rules: `C = (-1)^(L+S)` for positronium and `(-1)^n` for `n` photons:
  para-positronium (`L = S = 0`) needs an even number of photons, ortho-positronium
  (`L = 0, S = 1`) an odd one; `(-1)^n = 1` iff `n` is even.
* The lowest-order rate `Γ₀ = α⁵ m c²/(2ħ) = π α⁵ m c²/h` (with `α = 1/137.035999177`,
  `m c² = 0.51099895069 MeV` used as inputs, not as axioms) is **outside** the bar, and so is
  the first-order QED rate `Γ₁ = Γ₀(1 - (5 - π²/4) α/π)`: the measurement needs the
  higher-order (α² ln α and α²) terms. The full published QED value `7989.62 μs⁻¹`
  (Adkins, Fell, Sapirstein 2000) is quoted as a number, not derived here; it lies in the bar.
-/

namespace WikiPhysics.CParity

open WikiPhysics Real

/-! ## Selection rules -/

/-- C parity of a fermion–antifermion state, `(-1)^(L+S)`. -/
def cpar (L S : ℕ) : ℤ := (-1) ^ (L + S)

/-- C parity of `n` photons. -/
def cphotons (n : ℕ) : ℤ := (-1) ^ n

theorem para_even : cpar 0 0 = cphotons 2 := by decide
theorem ortho_odd : cpar 0 1 = cphotons 3 := by decide
theorem ortho_not_two : cpar 0 1 ≠ cphotons 2 := by decide
theorem para_not_three : cpar 0 0 ≠ cphotons 3 := by decide

/-- `n` photons have `C = +1` iff `n` is even. -/
theorem photons_even_iff (n : ℕ) : cphotons n = 1 ↔ Even n := by
  unfold cphotons
  exact neg_one_pow_eq_one_iff_even (by decide)

/-! ## π⁰ → 3γ -/

axiom BR3 : ℝ
axiom BR3_bar : (0:ℝ) ≤ BR3 ∧ BR3 ≤ 3.1e-8

def pi3_bar : Bar := ⟨0, 3.1e-8⟩

/-- C conservation: the branching ratio is zero. -/
def BR3_theory : ℝ := 0

theorem BR3_within_error_bar : pi3_bar.mem BR3_theory := by
  unfold pi3_bar BR3_theory; constructor <;> norm_num

/-- A C-violating decay of electromagnetic strength, `BR ~ α/π`, with `α/π > 0.0023`. -/
theorem em_strength_C_violation_outside_error_bar (x : ℝ) (hx : 0.0023 < x) : ¬ pi3_bar.mem x := by
  unfold pi3_bar; intro h; have := h.2; linarith

/-! ## Para-positronium -/

axiom Gp : ℝ
axiom Gp_bar : (7990.9e6 - 1.7e6:ℝ) ≤ Gp ∧ Gp ≤ 7990.9e6 + 1.7e6

def pPs_bar : Bar := pm 7990.9e6 1.7e6

noncomputable def α : ℝ := 1 / 137.035999177
def mc2 : ℝ := 0.51099895069e6 * e
/-- `α⁵ m c² / h`, so that `Γ₀ = K π`. -/
noncomputable def K : ℝ := α ^ 5 * mc2 / h

theorem K_bounds : (2.5568e9:ℝ) < K ∧ K < 2.5569e9 := by
  unfold K α mc2 e h; constructor <;> norm_num

/-- Lowest order: `Γ₀ = α⁵ m c²/(2ħ) = K π`. -/
noncomputable def Γ0 : ℝ := K * π

theorem lowest_order_outside_error_bar : ¬ pPs_bar.mem Γ0 := by
  unfold pPs_bar Γ0
  intro hm
  have h2 := hm.2
  have hK := K_bounds
  have hp := Real.pi_gt_d4
  have : (2.5568e9:ℝ) * 3.1415 < K * π := mul_lt_mul'' hK.1 hp (by norm_num) (by norm_num)
  norm_num at this h2
  linarith

/-- First order: `Γ₁ = Γ₀ (1 - (5 - π²/4) α/π) = K (π - 5α + α π²/4)`. -/
noncomputable def Γ1 : ℝ := K * (π - 5 * α + α * π ^ 2 / 4)

theorem Γ1_eq : Γ1 = Γ0 * (1 - (5 - π ^ 2 / 4) * α / π) := by
  unfold Γ1 Γ0
  have hp := Real.pi_pos
  field_simp
  ring

theorem first_order_outside_error_bar : ¬ pPs_bar.mem Γ1 := by
  unfold pPs_bar
  intro hm
  have h1 := hm.1
  have hα : α = 1 / 137.035999177 := rfl
  have hαpos : 0 < α := by rw [hα]; norm_num
  have hαs : α < 0.01 := by rw [hα]; norm_num
  have hp1 := Real.pi_lt_d4
  have hp0 := Real.pi_gt_d4
  have hsq : π ^ 2 < 3.1416 ^ 2 := by nlinarith
  have hf : π - 5 * α + α * π ^ 2 / 4 < 3.1416 - 5 * α + α * 3.1416 ^ 2 / 4 := by nlinarith
  have hfpos : 0 < π - 5 * α + α * π ^ 2 / 4 := by nlinarith [sq_nonneg π]
  have hK := K_bounds
  have hm2 : K * (π - 5 * α + α * π ^ 2 / 4) < 2.5569e9 * (3.1416 - 5 * α + α * 3.1416 ^ 2 / 4) :=
    mul_lt_mul'' hK.2 hf (by linarith [hK.1]) hfpos.le
  have hnum : (2.5569e9:ℝ) * (3.1416 - 5 * α + α * 3.1416 ^ 2 / 4) < 7990.9e6 - 1.7e6 := by
    rw [hα]; norm_num
  unfold Γ1 at h1
  norm_num at h1
  linarith

/-- Published full QED value (Adkins, Fell, Sapirstein 2000), quoted, not derived. -/
def Gp_QED : ℝ := 7989.62e6

theorem Gp_QED_within_error_bar : pPs_bar.mem Gp_QED := by
  unfold pPs_bar Gp_QED; constructor <;> norm_num

end WikiPhysics.CParity
