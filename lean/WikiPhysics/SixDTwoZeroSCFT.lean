import WikiPhysics.Basic

/-!
# The six-dimensional (2,0) superconformal field theory — counting checks

The (2,0) theory has no Lagrangian and no measured observable. The only experimental input
here is the scale that the M-theory construction (N coincident M5-branes) refers to:

* Experimental axiom: Newton's constant, G = (6.67430 ± 0.00015)·10⁻¹¹ m³ kg⁻¹ s⁻² (CODATA 2018).
* Within: for every G in the bar, the squared Planck length ℓ_P² = ħG/c³ (ħ = 1.054571817·10⁻³⁴ J s,
  truncated to ten digits, far below the G bar) lies in [2.6122, 2.6124]·10⁻⁷⁰ m². This only
  propagates the CODATA bar; it is not a test of the (2,0) theory, which no experiment touches.
* Excluded: the value obtained from the rounded G = 6.7·10⁻¹¹.
* Calculations (exact arithmetic, no axiom): on-shell degrees of freedom of the free tensor
  multiplet, 5 + 3 = 8 bosonic = 8 fermionic; 16 Poincaré and 32 superconformal supercharges;
  dim so(6,2) + dim usp(4) = 28 + 10 = 38; the anomaly coefficient c = 4·d·h + r for every ADE
  type, c(A_{N−1}) = 4N³ − 3N − 1 for all N; the A₁ value 25 is above the rigorous numerical
  bootstrap bound c > 21.45 (Beem–Lemos–Rastelli–van Rees 2015), while the free tensor
  multiplet (c = 1) is below it. The bootstrap bound is a numerical theorem, not a measurement.
-/

namespace WikiPhysics.SixDTwoZeroSCFT

axiom bigG : ℝ
axiom codata2018_G : (pm 6.67430e-11 0.00015e-11).mem bigG

/-- Squared Planck length ħG/c³. -/
noncomputable def planckLengthSq (g : ℝ) : ℝ := 1.054571817e-34 * g / 299792458 ^ 3

theorem planck_length_within_error_bar (g : ℝ) (hg : (pm 6.67430e-11 0.00015e-11).mem g) :
    2.6122e-70 ≤ planckLengthSq g ∧ planckLengthSq g ≤ 2.6124e-70 := by
  unfold planckLengthSq
  unfold pm Bar.mem at hg
  obtain ⟨h1, h2⟩ := hg
  constructor
  · rw [le_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_le_iff₀ (by norm_num)]; nlinarith

theorem planck_length_from_codata : 2.6122e-70 ≤ planckLengthSq bigG ∧ planckLengthSq bigG ≤ 2.6124e-70 :=
  planck_length_within_error_bar bigG codata2018_G

/-- Rounding G to 6.7·10⁻¹¹ moves ℓ_P² outside the propagated bar. -/
theorem rounded_G_excluded : ¬ (planckLengthSq 6.7e-11 ≤ 2.6124e-70) := by
  unfold planckLengthSq; rw [div_le_iff₀ (by norm_num)]; norm_num

/-- A self-dual 2-form in six dimensions: (D−2)(D−3)/2 = 6 states, halved by self-duality. -/
theorem selfdual_two_form_dof : (6 - 2) * (6 - 3) / 2 / 2 = 3 := by norm_num

/-- Tensor multiplet: 5 scalars + 3 = 8 bosonic states = 8 fermionic states. -/
theorem tensor_multiplet_balanced : (5 : ℕ) + 3 = 8 := by norm_num

/-- Two chiral 6D spinor supercharges of 8 real components each; conformal symmetry doubles them. -/
theorem supercharges : (2 : ℕ) * 8 = 16 ∧ 2 * 16 = 32 := by norm_num

/-- Bosonic part of osp(8*|4): so(6,2) has 8·7/2 = 28 generators, usp(4) ≅ so(5) has 5·4/2 = 10. -/
theorem bosonic_dimension : (8 : ℕ) * 7 / 2 + 5 * 4 / 2 = 38 := by norm_num

/-- Anomaly coefficient c = 4·d·h + r (normalised so a free tensor multiplet has c = 1). -/
def anomalyC (d h r : ℕ) : ℕ := 4 * d * h + r

theorem c_A1 : anomalyC 3 2 1 = 25 := by decide
theorem c_D4 : anomalyC 28 6 4 = 676 := by decide
theorem c_E6 : anomalyC 78 12 6 = 3750 := by decide
theorem c_E7 : anomalyC 133 18 7 = 9583 := by decide
theorem c_E8 : anomalyC 248 30 8 = 29768 := by decide

/-- For A_{N−1}: d = N² − 1, h = N, r = N − 1 gives c = 4N³ − 3N − 1 (stated over ℤ). -/
theorem c_A_series (N : ℤ) : 4 * (N ^ 2 - 1) * N + (N - 1) = 4 * N ^ 3 - 3 * N - 1 := by ring

/-- For D_N: d = N(2N − 1), h = 2N − 2, r = N gives c = 16N³ − 24N² + 9N. -/
theorem c_D_series (N : ℤ) : 4 * (N * (2 * N - 1)) * (2 * N - 2) + N = 16 * N ^ 3 - 24 * N ^ 2 + 9 * N := by
  ring

/-- The A₁ theory lies above the rigorous bootstrap bound c > 21.45. -/
theorem A1_allowed_by_bootstrap : (21.45 : ℝ) < 25 := by norm_num

/-- The free tensor multiplet (c = 1) is excluded as an interacting (2,0) theory by that bound. -/
theorem free_tensor_excluded : ¬ ((21.45 : ℝ) < 1) := by norm_num

/-- Large N: for N = 10, c = 3969 versus 4N³ = 4000, a 0.8 % correction. -/
theorem large_N_ten : (4 : ℤ) * 10 ^ 3 - 3 * 10 - 1 = 3969 := by norm_num

end WikiPhysics.SixDTwoZeroSCFT
