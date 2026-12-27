import WikiPhysics.Basic

/-!
# Beer–Lambert law (חוק באר-למברט)

Checks of the derivations and worked numbers in the article.

Exact statements:
* `attenuation_solves_ode`: `I(z) = I₀ e^{-k z}` satisfies `dI/dz = -k I`
  (the slab argument `dI = -σ n I dz`).
* `layers_multiply`: transmission through two layers is the product,
  `T(z₁ + z₂) = T(z₁) T(z₂)` — absorbances add.
* `slabs_le_exp`: dividing a sample of optical depth `τ` into `N` slabs, each
  blocking the fraction `τ/N`, gives `(1 - τ/N)^N ≤ e^{-τ}` (thick slabs
  double-count shadowed molecules).
* `stray_light_limit_bound`: with stray light `s > 0` the measured transmittance
  `(T + s)/(1 + s)` is always at least `s/(1 + s)`, whatever `T ≥ 0`.
* `saturation_solution`: `F(I) = ln I + I/I_sat` has derivative
  `1/I + 1/I_sat`, the separated form of `dI/dz = -α₀ I/(1 + I/I_sat)`.
* `lambert_complex_index`: the intensity `e^{-2κωz/c}` is the square of the
  amplitude factor `e^{-κωz/c}`.

Worked numbers:
* `sigma_per_eps`: `1000 · ln 10 / N_A ∈ (3.823, 3.824)·10⁻²¹ cm²` per
  `L mol⁻¹ cm⁻¹`, with `ln 10` taken as the rounded input `2.302585`;
  `sigma_nadh`: for `ε = 6220`, `σ ∈ (2.378, 2.379)·10⁻¹⁷ cm²`;
* `nadh_conc`: `0.311/6220 = 5·10⁻⁵ M`; `nadh_rate`: `0.0622/6220 = 10⁻⁵ M/min`;
* `mixture_cramer`: the two-dye example gives `x = 4·10⁻⁵`, `y = 3·10⁻⁵` M;
* `slabs_10`, `slabs_100`: `0.9¹⁰ ∈ (0.348, 0.349)`, `0.99¹⁰⁰ ∈ (0.366, 0.367)`;
* `stray_*`: the measured transmittances `0.10090`, `0.010989`, `0.001998`;
* `poly_*`: `(0.1 + 0.3162)/2 = 0.2081`, `(0.01 + 0.1)/2 = 0.055`;
* `alpha_kappa`: `4π·10⁻⁶/(5·10⁻⁷ m) ∈ (25.13, 25.14) m⁻¹`;
* `airmass_60`: `sec 60° = 2`;
* `ozone_column`, `ozone_tau_254`, `ozone_tau_300`: `300 DU = 8.061·10¹⁸ cm⁻²`,
  `τ(254 nm) ∈ (88, 89)` and `τ(300 nm) ∈ (2.4, 2.5)`.

No experimental axiom. The coefficients used (`ε₃₄₀(NADH) = 6220`, the ozone cross
sections `1.1·10⁻¹⁷` and `3·10⁻¹⁹ cm²`) are quoted from memory as round inputs, and
the article states them as approximate; the dye coefficients and the Langley data
are illustrative. Not checked here: the base-10 logarithms (`A_meas = 0.996`,
`1.959`, `2.699`, `0.682`, `1.260`) and the exponentials (`e^{-0.3}`, `e^{-0.6}`,
`e^{-89}`, `e^{-2.4}`).
-/

namespace WikiPhysics.BeerLambertLaw

noncomputable section

theorem attenuation_solves_ode (I0 k z : ℝ) :
    HasDerivAt (fun z => I0 * Real.exp (-k * z)) (-k * (I0 * Real.exp (-k * z))) z := by
  have := (((hasDerivAt_id z).const_mul (-k)).exp).const_mul I0
  convert this using 1
  simp only [id, mul_one]
  ring

theorem layers_multiply (k z1 z2 : ℝ) :
    Real.exp (-k * (z1 + z2)) = Real.exp (-k * z1) * Real.exp (-k * z2) := by
  rw [← Real.exp_add]; ring_nf

theorem slabs_le_exp (τ : ℝ) (N : ℕ) (hN : 0 < N) (h : τ / N ≤ 1) :
    (1 - τ / N) ^ N ≤ Real.exp (-τ) := by
  have h0 : 0 ≤ 1 - τ / N := by linarith
  have h1 : 1 - τ / N ≤ Real.exp (-(τ / N)) := by
    have := Real.add_one_le_exp (-(τ / N)); linarith
  calc (1 - τ / N) ^ N ≤ (Real.exp (-(τ / N))) ^ N := pow_le_pow_left₀ h0 h1 N
    _ = Real.exp (-τ) := by
      rw [← Real.exp_nat_mul]
      congr 1
      have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      field_simp

theorem stray_light_limit_bound (T s : ℝ) (hT : 0 ≤ T) (hs : 0 < s) :
    s / (1 + s) ≤ (T + s) / (1 + s) := by
  apply div_le_div_of_nonneg_right _ (by linarith)
  linarith

theorem saturation_solution (Isat I : ℝ) (hI : 0 < I) :
    HasDerivAt (fun I => Real.log I + I / Isat) (1 / I + 1 / Isat) I := by
  have h1 := Real.hasDerivAt_log hI.ne'
  have h2 := (hasDerivAt_id I).div_const Isat
  exact (h1.add h2).congr_deriv (by ring)

theorem lambert_complex_index (κ ω z c : ℝ) :
    (Real.exp (-κ * ω * z / c)) ^ 2 = Real.exp (-2 * κ * ω * z / c) := by
  rw [sq, ← Real.exp_add]; ring_nf

/-! ## Numbers -/

def ln10 : ℝ := 2.302585
def NA : ℝ := 6.02214076e23

theorem sigma_per_eps :
    3.823e-21 < 1000 * ln10 / NA ∧ 1000 * ln10 / NA < 3.824e-21 := by
  unfold ln10 NA; constructor <;> norm_num

theorem sigma_nadh :
    2.378e-17 < 1000 * ln10 / NA * 6220 ∧ 1000 * ln10 / NA * 6220 < 2.379e-17 := by
  unfold ln10 NA; constructor <;> norm_num

theorem nadh_conc : (0.311 : ℝ) / (6220 * 1) = 5e-5 := by norm_num
theorem nadh_rate : (0.0622 : ℝ) / 6220 = 1e-5 := by norm_num

theorem mixture_cramer :
    (12000 : ℝ) * 10000 - 3000 * 2000 = 1.14e8 ∧
    ((0.57 : ℝ) * 10000 - 3000 * 0.38) / 1.14e8 = 4e-5 ∧
    ((12000 : ℝ) * 0.38 - 2000 * 0.57) / 1.14e8 = 3e-5 ∧
    (12000 : ℝ) * 4e-5 + 3000 * 3e-5 = 0.57 ∧
    (2000 : ℝ) * 4e-5 + 10000 * 3e-5 = 0.38 := by norm_num

theorem slabs_10 : 0.348 < (0.9 : ℝ) ^ 10 ∧ (0.9 : ℝ) ^ 10 < 0.349 := by
  constructor <;> norm_num

theorem slabs_100 : 0.366 < (0.99 : ℝ) ^ 100 ∧ (0.99 : ℝ) ^ 100 < 0.367 := by
  constructor <;> norm_num

theorem stray_1 : 0.10089 < ((0.1 : ℝ) + 0.001) / 1.001 ∧ ((0.1 : ℝ) + 0.001) / 1.001 < 0.10091 := by
  constructor <;> norm_num
theorem stray_2 : 0.010988 < ((0.01 : ℝ) + 0.001) / 1.001 ∧ ((0.01 : ℝ) + 0.001) / 1.001 < 0.010990 := by
  constructor <;> norm_num
theorem stray_3 : 0.001997 < ((0.001 : ℝ) + 0.001) / 1.001 ∧ ((0.001 : ℝ) + 0.001) / 1.001 < 0.001999 := by
  constructor <;> norm_num

theorem poly_1 : ((0.1 : ℝ) + 0.3162) / 2 = 0.2081 := by norm_num
theorem poly_2 : ((0.01 : ℝ) + 0.1) / 2 = 0.055 := by norm_num

theorem alpha_kappa :
    25.13 < 4 * Real.pi * 1e-6 / 5e-7 ∧ 4 * Real.pi * 1e-6 / 5e-7 < 25.14 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

theorem airmass_60 : 1 / Real.cos (Real.pi / 3) = 2 := by
  rw [Real.cos_pi_div_three]; norm_num

theorem ozone_column : (300 : ℝ) * 2.687e16 = 8.061e18 := by norm_num

theorem ozone_tau_254 : 88 < (1.1e-17 : ℝ) * 8.061e18 ∧ (1.1e-17 : ℝ) * 8.061e18 < 89 := by
  constructor <;> norm_num

theorem ozone_tau_300 : 2.4 < (3e-19 : ℝ) * 8.061e18 ∧ (3e-19 : ℝ) * 8.061e18 < 2.5 := by
  constructor <;> norm_num

end

end WikiPhysics.BeerLambertLaw
