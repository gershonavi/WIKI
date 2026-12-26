import WikiPhysics.Basic

/-!
# Fermi–Dirac statistics — סטטיסטיקת פרמי–דיראק

Exact checks of the derivations in the article, with `y = (ε − μ)/(k_B T)`:
* `grand_canonical`: one level with occupations 0 or 1 has `Z = 1 + e^{−y}` and mean occupation
  `e^{−y}/(1 + e^{−y}) = 1/(e^y + 1) = f(y)`;
* `particle_hole`: `f(y) + f(−y) = 1` (symmetry about μ);
* `f_hasDerivAt`: `f'(y) = −f(y)(1 − f(y))`, and `variance_le`: `f(1 − f) ≤ 1/4`;
* `f_at_one`: `f(1) = 1/(e + 1) ∈ (0.2689, 0.2690)`;
* `canonical_two_fermions`: two fermions on levels 0, 1, 2 (units of kT): the exact canonical
  occupation of the lowest level `(x + x²)/(x + x² + x³)` with `x = e^{−1}` equals `(1+x)/(1+x+x²)`,
  and `canonical_n0_value` puts it in (0.909, 0.911);
* `kF_lower`: for copper (n = 8.47·10²⁸ m⁻³), any `k_F > 0` with `k_F³ = 3π²n` exceeds 1.3·10¹⁰ m⁻¹;
* `sommerfeld_ratio`: `(π²/3)(300/81600) ∈ (0.0120, 0.0122)`.

**Experimental axiom (our bar).** The electronic specific-heat coefficient of copper,
`γ_Cu ∈ [0.68, 0.71]` mJ mol⁻¹ K⁻², a bar chosen by us around the tabulated 0.695.
`free_electron_gamma_outside_error_bar`: the free-electron value
`γ = π² N_A k_B² m_e/(ħ² k_F²) = 4π⁴ N_A k_B² m_e/(h² k_F²)` (one electron per atom) is below the bar,
using only `k_F > 1.3·10¹⁰ m⁻¹`, π < 3.1416 and the CODATA bar on `m_e`.
The excess is the usual effective-mass enhancement (m*/m ≈ 1.38).
-/

namespace WikiPhysics.FermiDiracStatistics

noncomputable section

open Real

/-- Fermi–Dirac occupation as a function of `y = (ε − μ)/kT`. -/
def f (y : ℝ) : ℝ := 1 / (Real.exp y + 1)

theorem grand_canonical (y : ℝ) : Real.exp (-y) / (1 + Real.exp (-y)) = f y := by
  unfold f
  rw [Real.exp_neg]
  have h1 : Real.exp y ≠ 0 := (Real.exp_pos y).ne'
  have h2 : Real.exp y + 1 ≠ 0 := by positivity
  have h3 : 1 + Real.exp y ≠ 0 := by positivity
  first | (field_simp; ring) | field_simp

theorem particle_hole (y : ℝ) : f y + f (-y) = 1 := by
  unfold f
  rw [Real.exp_neg]
  have h1 : Real.exp y ≠ 0 := (Real.exp_pos y).ne'
  have h2 : Real.exp y + 1 ≠ 0 := by positivity
  have h3 : 1 + Real.exp y ≠ 0 := by positivity
  first | (field_simp; ring) | field_simp

theorem f_hasDerivAt (y : ℝ) : HasDerivAt f (-(f y * (1 - f y))) y := by
  have h1 : HasDerivAt (fun t => Real.exp t + 1) (Real.exp y) y := (Real.hasDerivAt_exp y).add_const 1
  have h3 : Real.exp y + 1 ≠ 0 := by positivity
  have h2 := h1.inv h3
  have hf : f = fun t => (Real.exp t + 1)⁻¹ := by
    funext t; unfold f; rw [one_div]
  have hv : -(f y * (1 - f y)) = -Real.exp y / (Real.exp y + 1) ^ 2 := by
    unfold f
    first | (field_simp; ring) | field_simp
  rw [hv, hf]
  exact h2

theorem variance_le (y : ℝ) : f y * (1 - f y) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (f y - 1 / 2)]

theorem f_at_one : (0.2689 : ℝ) < f 1 ∧ f 1 < 0.2690 := by
  unfold f
  have e1 := Real.exp_one_gt_d9
  have e2 := Real.exp_one_lt_d9
  have hp : 0 < Real.exp 1 + 1 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem canonical_two_fermions (x : ℝ) (hx : 0 < x) :
    (x + x ^ 2) / (x + x ^ 2 + x ^ 3) = (1 + x) / (1 + x + x ^ 2) := by
  have h1 : x + x ^ 2 + x ^ 3 ≠ 0 := by positivity
  have h2 : 1 + x + x ^ 2 ≠ 0 := by positivity
  rw [div_eq_div_iff h1 h2]
  ring

theorem canonical_n0_value :
    (0.909 : ℝ) < (1 + Real.exp (-1)) / (1 + Real.exp (-1) + Real.exp (-1) ^ 2) ∧
    (1 + Real.exp (-1)) / (1 + Real.exp (-1) + Real.exp (-1) ^ 2) < 0.911 := by
  have e1 := Real.exp_one_gt_d9
  have e2 := Real.exp_one_lt_d9
  have hx : Real.exp (-1) = 1 / Real.exp 1 := by rw [Real.exp_neg, one_div]
  have hp : 0 < Real.exp 1 := Real.exp_pos 1
  have x1 : (0.3678 : ℝ) < Real.exp (-1) := by
    rw [hx, lt_div_iff₀ hp]; nlinarith
  have x2 : Real.exp (-1) < (0.3679 : ℝ) := by
    rw [hx, div_lt_iff₀ hp]; nlinarith
  have hD : 0 < 1 + Real.exp (-1) + Real.exp (-1) ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hD]; nlinarith
  · rw [div_lt_iff₀ hD]; nlinarith

theorem kF_lower (k : ℝ) (hk0 : 0 < k) (hk : k ^ 3 = 3 * π ^ 2 * 8.47e28) : (1.3e10 : ℝ) < k := by
  by_contra hc
  push_neg at hc
  have h3 : k ^ 3 ≤ (1.3e10 : ℝ) ^ 3 := pow_le_pow_left₀ hk0.le hc 3
  have p1 := Real.pi_gt_d4
  have hp2 : (3.1415 : ℝ) ^ 2 < π ^ 2 := by nlinarith
  nlinarith

theorem sommerfeld_ratio : (0.0120 : ℝ) < π ^ 2 / 3 * (300 / 81600) ∧ π ^ 2 / 3 * (300 / 81600) < 0.0122 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have a : (3.1415 : ℝ) ^ 2 < π ^ 2 := by nlinarith
  have b : π ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
  constructor <;> nlinarith

/-- Free-electron Sommerfeld coefficient (J mol⁻¹ K⁻²) for a given Fermi wavevector. -/
def gammaFree (k : ℝ) : ℝ := 4 * π ^ 4 * NA * kB ^ 2 * m_e / (h ^ 2 * k ^ 2)

/-- Measured electronic specific-heat coefficient of copper (J mol⁻¹ K⁻²). -/
axiom gammaCu : ℝ
/-- Our bar around the tabulated 0.695 mJ mol⁻¹ K⁻². -/
axiom gammaCu_bar : (0.68e-3 : ℝ) ≤ gammaCu ∧ gammaCu ≤ 0.71e-3

theorem free_electron_gamma_outside_error_bar (k : ℝ) (hk0 : 0 < k)
    (hk : k ^ 3 = 3 * π ^ 2 * 8.47e28) : gammaFree k < gammaCu := by
  have hkl := kF_lower k hk0 hk
  have hk2 : (1.3e10 : ℝ) ^ 2 < k ^ 2 := pow_lt_pow_left₀ hkl (by norm_num) (by norm_num)
  have p2 := Real.pi_lt_d4
  have hπ4 : π ^ 4 < (97.5 : ℝ) := by
    have : π ^ 4 < (3.1416 : ℝ) ^ 4 := pow_lt_pow_left₀ p2 Real.pi_pos.le (by norm_num)
    nlinarith
  have hA : π ^ 4 * m_e < 97.5 * 9.1093837167e-31 :=
    mul_lt_mul hπ4 m_e_bar.2 m_e_pos (by norm_num)
  have hpos : 0 < h ^ 2 * k ^ 2 := by
    have : (0 : ℝ) < h := by unfold h; norm_num
    positivity
  have hg : gammaFree k < 0.68e-3 := by
    unfold gammaFree
    rw [div_lt_iff₀ hpos]
    have hr : 4 * π ^ 4 * NA * kB ^ 2 * m_e = (4 * NA * kB ^ 2) * (π ^ 4 * m_e) := by ring
    rw [hr]
    unfold NA kB h
    nlinarith
  linarith [gammaCu_bar.1]

end

end WikiPhysics.FermiDiracStatistics
