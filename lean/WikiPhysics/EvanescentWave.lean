import WikiPhysics.Basic

/-!
# Evanescent wave (גל דועך)

Checks of the derivations and worked numbers in the article.

Exact statements:
* `kappa_from_dispersion`: `k_x² + k_z² = k²` with `k_z = iκ` is `κ² = k_x² - k²`;
* `decay_solves`: `exp(-κz)` satisfies `f'' = κ² f`;
* `no_normal_flow`, `forward_flow`: over a period `∫ sin·cos = 0` (no mean energy flow away from the surface) and
  `∫ cos² = π` (the flow along the surface does not vanish);
* `two_waves_carry_flux`: a decaying and a growing wave together carry the flux `2κ(a₁b₂ - a₂b₁)`, independent of `z`;
* `frustrated_identity`: the two forms of the inverse transmission through a gap agree;
* `goos_haenchen`: the derivative of the reflection phase collapses to `2 k_x/(κ p)`.

Numbers: depth for glass–air at 45° and 500 nm, transmission at a gap `1/κ`, WR-90 waveguide below cut-off.

No experimental axiom: published measurements of the profile that we read state agreement with the exponential, but without
a decay constant and its uncertainty, so there is no number to bound honestly.

Not checked here: Maxwell's equations and the matching conditions, the waveguide dispersion relation.
-/

namespace WikiPhysics.EvanescentWave

noncomputable section

open Real

theorem kappa_from_dispersion (kx κ k : ℝ) :
    ((kx : ℂ) ^ 2 + (Complex.I * κ) ^ 2 = (k : ℂ) ^ 2) ↔ κ ^ 2 = kx ^ 2 - k ^ 2 := by
  have e : (kx : ℂ) ^ 2 + (Complex.I * κ) ^ 2 = ((kx ^ 2 - κ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [mul_pow, Complex.I_sq]; ring
  have e2 : (k : ℂ) ^ 2 = ((k ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e, e2, Complex.ofReal_inj]
  constructor <;> intro h <;> linarith

theorem decay_solves (κ z : ℝ) :
    HasDerivAt (fun z => exp (-κ * z)) (-κ * exp (-κ * z)) z ∧
    HasDerivAt (fun z => -κ * exp (-κ * z)) (κ ^ 2 * exp (-κ * z)) z := by
  have h : HasDerivAt (fun z : ℝ => exp (-κ * z)) (-κ * exp (-κ * z)) z := by
    have h0 : HasDerivAt (fun z : ℝ => -κ * z) (-κ) z := by
      simpa using (hasDerivAt_id z).const_mul (-κ)
    convert h0.exp using 1; ring
  refine ⟨h, ?_⟩
  convert h.const_mul (-κ) using 1; ring

theorem no_normal_flow : ∫ x in (0 : ℝ)..(2 * π), sin x * cos x = 0 := by
  rw [integral_sin_mul_cos₁]; simp

theorem forward_flow : ∫ x in (0 : ℝ)..(2 * π), cos x ^ 2 = π := by
  rw [integral_cos_sq]; simp

theorem two_waves_carry_flux (κ z a₁ a₂ b₁ b₂ : ℝ) :
    κ * ((a₁ * exp (-(κ * z)) + b₁ * exp (κ * z)) * (-a₂ * exp (-(κ * z)) + b₂ * exp (κ * z))
      - (a₂ * exp (-(κ * z)) + b₂ * exp (κ * z)) * (-a₁ * exp (-(κ * z)) + b₁ * exp (κ * z)))
      = 2 * κ * (a₁ * b₂ - a₂ * b₁) := by
  have h : exp (-(κ * z)) * exp (κ * z) = 1 := by rw [← exp_add]; simp
  linear_combination 2 * κ * (a₁ * b₂ - a₂ * b₁) * h

theorem frustrated_identity (p κ x : ℝ) (hp : p ≠ 0) (hκ : κ ≠ 0) :
    cosh x ^ 2 + ((κ / p - p / κ) / 2 * sinh x) ^ 2
      = 1 + ((p ^ 2 + κ ^ 2) / (2 * p * κ)) ^ 2 * sinh x ^ 2 := by
  have e : ((κ / p - p / κ) / 2) ^ 2 + 1 = ((p ^ 2 + κ ^ 2) / (2 * p * κ)) ^ 2 := by
    field_simp
    ring
  rw [cosh_sq, mul_pow, ← e]
  ring

theorem goos_haenchen (kx κ p : ℝ) (hp : p ≠ 0) (hκ : κ ≠ 0) :
    2 / (1 + (κ / p) ^ 2) * (kx / (κ * p) + κ * kx / p ^ 3) = 2 * kx / (κ * p) := by
  have h : 1 + (κ / p) ^ 2 ≠ 0 := by positivity
  have e : kx / (κ * p) + κ * kx / p ^ 3 = kx / (κ * p) * (1 + (κ / p) ^ 2) := by
    first | (field_simp; ring) | field_simp
  rw [e]
  generalize 1 + (κ / p) ^ 2 = s at h ⊢
  first | (field_simp; ring) | field_simp

/-! ## Numbers -/

/-- glass (1.5) to air at 45°: `(n sin θ)² - 1 = 1/8`, so `1/κ = λ√8/(2π)`, about 225 nm at 500 nm. -/
theorem glass_air_depth : (1.5 : ℝ) ^ 2 / 2 - 1 = 1 / 8 ∧
    (225 : ℝ) < 500 * sqrt 8 / (2 * π) ∧ 500 * sqrt 8 / (2 * π) < (225.2 : ℝ) := by
  have h1 := pi_gt_d4; have h2 := pi_lt_d4
  have s1 : (2.8284 : ℝ) < sqrt 8 := by rw [lt_sqrt (by norm_num)]; norm_num
  have s2 : sqrt 8 < (2.8285 : ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]; linarith
  · rw [div_lt_iff₀ (by positivity)]; linarith

/-- coefficient of `sinh²` at 45°: `p² = 9/8`, `κ² = 1/8` in units of `k₀²`. -/
theorem coefficient : ((9 / 8 + 1 / 8) ^ 2 / (4 * (9 / 8) * (1 / 8)) : ℝ) = 25 / 9 := by norm_num

theorem sinh_one_sq : (1.381 : ℝ) < sinh 1 ^ 2 ∧ sinh 1 ^ 2 < (1.3812 : ℝ) := by
  have h1 := exp_one_gt_d9; have h2 := exp_one_lt_d9
  have hp := exp_pos 1
  have i1 : (0.36787 : ℝ) < exp (-1) := by
    rw [exp_neg, lt_inv_comm₀ (by norm_num) hp]; norm_num; linarith
  have i2 : exp (-1) < (0.36789 : ℝ) := by
    rw [exp_neg, inv_lt_comm₀ hp (by norm_num)]; norm_num; linarith
  rw [sinh_eq]
  have a1 : (1.17519 : ℝ) < (exp 1 - exp (-1)) / 2 := by linarith
  have a2 : (exp 1 - exp (-1)) / 2 < (1.17521 : ℝ) := by linarith
  generalize (exp 1 - exp (-1)) / 2 = s at a1 a2 ⊢
  constructor <;> nlinarith

/-- a gap of one decay length passes 21%. -/
theorem gap_one_depth : (0.206 : ℝ) < 1 / (1 + 25 / 9 * sinh 1 ^ 2) ∧
    1 / (1 + 25 / 9 * sinh 1 ^ 2) < (0.208 : ℝ) := by
  have h := sinh_one_sq
  generalize sinh 1 ^ 2 = s at h ⊢
  obtain ⟨h1, h2⟩ := h
  have hs : 0 < 1 + 25 / 9 * s := by linarith
  constructor
  · rw [lt_div_iff₀ hs]; linarith
  · rw [div_lt_iff₀ hs]; linarith

/-- WR-90 waveguide, `a = 22.86 mm`: cut-off 6.557 GHz, and `1 - (f/f_c)²` at 5 GHz. -/
theorem waveguide : (6.557e9 : ℝ) < c / (2 * 0.02286) ∧ c / (2 * 0.02286) < (6.558e9 : ℝ) ∧
    (0.418 : ℝ) < 1 - (5e9 / 6.557e9) ^ 2 ∧ (1 - (5e9 / 6.557e9) ^ 2 : ℝ) < (0.419 : ℝ) := by
  unfold c; norm_num

end

end WikiPhysics.EvanescentWave
