import WikiPhysics.Basic

/-!
# Fuchs boundary conditions (תנאי השפה של פוקס)

**No experimental axiom.** The film examples use textbook values for copper
(ρ₀ = 1.68 × 10⁻⁸ Ω m, l = 39 nm, ρ₀l ≈ 6.6 × 10⁻¹⁶ Ω m², λ_F = 0.462 nm) and a hypothetical
thickness series chosen to illustrate how p is extracted. The specularity parameter is a fitted
quantity that depends on how a film was made, so there is no single measured value to compare
with; nothing here is an axiom.

What is checked:
* `homogeneous_mode`: `A e^{−z/λ}` has derivative `−A e^{−z/λ}/λ`, so `λ g' + g = 0` for the
  correction term (`homogeneous_mode_ode`).
* `fuchs_coefficient`: with `E = e^{−d/λ}` and `1 − pE ≠ 0`, `A = −(1−p)/(1−pE)` satisfies the
  Fuchs condition `1 + A = p (1 + A E)`.
* `depth_average_antideriv`: `−λ e^{−z/λ}` is an antiderivative of `e^{−z/λ}`;
  `depth_average`: `(λ/d)(1 − E) = (1 − E)/(d/λ)`.
* `sin_cubed_poly`: `c − c³/3` has derivative `1 − c²` (the `∫₀^{π/2} sin³θ dθ = 2/3` step after
  `c = cos θ`) and `sin_cubed_value`: `(1 − 1/3) − 0 = 2/3`.
* `sondheimer_jacobian`: `(1 − 1/t²) (1/t) (1/t²) = 1/t³ − 1/t⁵`.
* `thick_poly`: `u²/2 − u⁴/4` has derivative `u − u³`, and `thick_value`: its value at 1 is 1/4;
  `thick_limit`: `1 − (3(1−p)/(2κ)) · (1/4) = 1 − 3(1−p)/(8κ)`.
* `image_series_step`: `(1 − x)/(1 − p x) = 1 − (1−p) x/(1 − p x)` (first step of the image
  series).
* Numbers: `κ = 10/39`, the thick-film estimates 2.4625 and 1.73125 at 10 nm; the hypothetical
  thickness series (slope `1.68 × 10⁻⁸` Ω m, intercept `1.6 × 10⁻¹⁶` Ω m², `1 − p ∈ (0.646, 0.647)`);
  the film residual-resistance ratio `100 · 1.17/12.7 ∈ (9.2, 9.22)`; the Ziman–Soffer exponent
  `(4π · 0.1/0.462)² ∈ (7.39, 7.41)`, `e^{−x} < 0.001` for `x ≥ 7` and `e^{−0.0185} > 0.98`.

Not checked: the numerical values of the Fuchs–Sondheimer integral (2.69, 1.74, 12.7, 1.17),
the small-argument expansions of `E₃` and `E₅` and the constant `1 − γ`, and the convergence
of the image series.
-/

namespace WikiPhysics.FuchsBoundary
open WikiPhysics

noncomputable section

/-! ## The solution in the film -/

theorem homogeneous_mode (A lam z : ℝ) (hl : lam ≠ 0) :
    HasDerivAt (fun s => A * Real.exp (-s / lam)) (-(A * Real.exp (-z / lam)) / lam) z := by
  have h1 : HasDerivAt (fun s : ℝ => -s / lam) (-1 / lam) z := by
    have := (hasDerivAt_id' z).neg.div_const lam
    simpa using this
  have h2 := (h1.exp).const_mul A
  convert h2 using 1
  field_simp

theorem homogeneous_mode_ode (A lam z : ℝ) (hl : lam ≠ 0) :
    lam * (-(A * Real.exp (-z / lam)) / lam) + A * Real.exp (-z / lam) = 0 := by
  first | (field_simp; ring) | field_simp

/-- `A = −(1−p)/(1−pE)` satisfies `1 + A = p (1 + A E)`. -/
theorem fuchs_coefficient (p E : ℝ) (hK : 1 - p * E ≠ 0) :
    1 + -(1 - p) / (1 - p * E) = p * (1 + -(1 - p) / (1 - p * E) * E) := by
  have hK' : (1 - p * E) * (1 - p * E)⁻¹ = 1 := mul_inv_cancel₀ hK
  simp only [div_eq_mul_inv]
  linear_combination (-(1 - p)) * hK'

/-! ## Averages -/

theorem depth_average_antideriv (lam z : ℝ) (hl : lam ≠ 0) :
    HasDerivAt (fun s => -lam * Real.exp (-s / lam)) (Real.exp (-z / lam)) z := by
  have h1 : HasDerivAt (fun s : ℝ => -s / lam) (-1 / lam) z := by
    have := (hasDerivAt_id' z).neg.div_const lam
    simpa using this
  have h2 := (h1.exp).const_mul (-lam)
  convert h2 using 1
  first | (field_simp; ring) | field_simp

theorem depth_average (lam d E : ℝ) (hl : lam ≠ 0) (hd : d ≠ 0) :
    lam / d * (1 - E) = (1 - E) / (d / lam) := by
  first | (field_simp; ring) | field_simp

theorem sin_cubed_poly (c : ℝ) :
    HasDerivAt (fun x : ℝ => x - x ^ 3 / 3) (1 - c ^ 2) c := by
  have h := (hasDerivAt_id' c).sub ((hasDerivAt_pow 3 c).div_const 3)
  convert h using 1
  first | (push_cast; ring) | (norm_num; ring) | norm_num

theorem sin_cubed_value : ((1 : ℝ) - 1 ^ 3 / 3) - (0 - 0 ^ 3 / 3) = 2 / 3 := by norm_num

theorem sondheimer_jacobian (t : ℝ) (ht : t ≠ 0) :
    (1 - 1 / t ^ 2) * (1 / t) * (1 / t ^ 2) = 1 / t ^ 3 - 1 / t ^ 5 := by
  first | (field_simp; ring) | field_simp

theorem thick_poly (u : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 2 / 2 - x ^ 4 / 4) (u - u ^ 3) u := by
  have h := ((hasDerivAt_pow 2 u).div_const 2).sub ((hasDerivAt_pow 4 u).div_const 4)
  convert h using 1
  first | (push_cast; ring) | (norm_num; ring) | norm_num

theorem thick_value : ((1 : ℝ) ^ 2 / 2 - 1 ^ 4 / 4) - (0 ^ 2 / 2 - 0 ^ 4 / 4) = 1 / 4 := by norm_num

theorem thick_limit (p κ : ℝ) (hk : κ ≠ 0) :
    1 - 3 * (1 - p) / (2 * κ) * (1 / 4) = 1 - 3 * (1 - p) / (8 * κ) := by
  first | (field_simp; ring) | field_simp

theorem image_series_step (p x : ℝ) (hK : 1 - p * x ≠ 0) :
    (1 - x) / (1 - p * x) = 1 - (1 - p) * x / (1 - p * x) := by
  have hK' : (1 - p * x) * (1 - p * x)⁻¹ = 1 := mul_inv_cancel₀ hK
  simp only [div_eq_mul_inv]
  linear_combination hK'

/-! ## Worked numbers -/

theorem kappa_cu : (0.2564 : ℝ) < 10 / 39 ∧ (10 / 39 : ℝ) < 0.2565 := by
  constructor <;> norm_num

theorem thick_estimates : 1 + 3 / (8 * (10 / 39 : ℝ)) = 2.4625 ∧
    1 + 3 * (1 - 0.5) / (8 * (10 / 39 : ℝ)) = 1.73125 := by
  constructor <;> norm_num

theorem series_slope : ((1.840e-15 : ℝ) - 1.000e-15) / 50e-9 = 1.68e-8 := by norm_num

theorem series_intercept : (1.000e-15 : ℝ) - 1.68e-8 * 5e-8 = 1.6e-16 := by norm_num

theorem series_one_minus_p : (0.646 : ℝ) < 8 * 1.6e-16 / (3 * 6.6e-16) ∧
    (8 * 1.6e-16 / (3 * 6.6e-16) : ℝ) < 0.647 := by
  constructor <;> norm_num

theorem film_rrr : (9.2 : ℝ) < 100 * 1.17 / 12.7 ∧ (100 * 1.17 / 12.7 : ℝ) < 9.22 := by
  constructor <;> norm_num

theorem zs_exponent : (7.39 : ℝ) < (4 * Real.pi * 0.1 / 0.462) ^ 2 ∧
    (4 * Real.pi * 0.1 / 0.462) ^ 2 < 7.41 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have a1 : (2.7199 : ℝ) < 4 * Real.pi * 0.1 / 0.462 := by
    rw [lt_div_iff₀ (by norm_num)]; linarith
  have a2 : 4 * Real.pi * 0.1 / 0.462 < (2.7201 : ℝ) := by
    rw [div_lt_iff₀ (by norm_num)]; linarith
  constructor
  · nlinarith
  · nlinarith

theorem zs_normal (x : ℝ) (hx : 7 ≤ x) : Real.exp (-x) < 0.001 := by
  have e1 := Real.exp_one_gt_d9
  have h7 : Real.exp 7 = Real.exp 1 ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
  have hb : (2.718 : ℝ) ^ 7 < Real.exp 1 ^ 7 :=
    pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
  have h1000 : (1000 : ℝ) < Real.exp 7 := by
    rw [h7]; have : (1000 : ℝ) < 2.718 ^ 7 := by norm_num
    linarith
  have hmono : Real.exp 7 ≤ Real.exp x := Real.exp_le_exp.mpr hx
  have hpos : 0 < Real.exp x := Real.exp_pos x
  rw [Real.exp_neg]
  rw [inv_lt_comm₀ hpos (by norm_num)]
  first | linarith | (norm_num; linarith)

theorem zs_grazing : (0.98 : ℝ) < Real.exp (-0.0185) := by
  have := Real.add_one_le_exp (-0.0185 : ℝ)
  linarith

end

end WikiPhysics.FuchsBoundary
