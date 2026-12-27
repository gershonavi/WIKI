import WikiPhysics.Basic

/-!
# Conformal symmetry (סימטריה קונפורמית)

Checks of the derivations and worked numbers in the article.

Exact statements (in two dimensions for the geometry, which already contains the general algebra):
* `inversion_distance`: `|x' - y'|² = |x - y|²/(|x|²|y|²)` for the inversion `x' = x/|x|²`;
* `special_conformal`: inversion, translation by `-b`, inversion gives `(x - b|x|²)/(1 - 2b·x + |b|²|x|²)`;
* `generator_count`: `d + d(d-1)/2 + 1 + d = (d+1)(d+2)/2`, 10 for `d = 3` and 15 for `d = 4`;
* `cross_ratio_inversion`: the cross ratio of four points on a line is unchanged by inversion;
* `image_charge`: the image charge makes the sphere an equipotential at zero (for every point of it);
* `radiation`: a traceless tensor gives `p = u/3`, and `u = u₀/a⁴` solves `d(u a³) = -p d(a³)`.

Numbers: the worked inversion, the corner field, the image-charge example.

Experiment (one axiom):
* `alpha_SF6` with `alpha_SF6_bar`: heat-capacity exponent of SF₆ at its critical point,
  `0.1105 (+0.025, -0.027)` (published bar, Haupt and Straub 1999, quoted from memory).
* `conformal_within_error_bar`: `α = 2 - 3/(3 - Δ)` with the conformal-bootstrap value `Δ = 1.41263`
  is 0.110, inside the bar. `Δ` is an input, not derived here.
* `mean_field_outside_error_bar`: the van der Waals value 0 is excluded.

Not checked here: Liouville's theorem, the commutators, the correlation functions, Smirnov's theorem.
-/

namespace WikiPhysics.ConformalSymmetry

noncomputable section

theorem inversion_distance (x1 x2 y1 y2 : ℝ) (hx : x1 ^ 2 + x2 ^ 2 ≠ 0) (hy : y1 ^ 2 + y2 ^ 2 ≠ 0) :
    (x1 / (x1 ^ 2 + x2 ^ 2) - y1 / (y1 ^ 2 + y2 ^ 2)) ^ 2
      + (x2 / (x1 ^ 2 + x2 ^ 2) - y2 / (y1 ^ 2 + y2 ^ 2)) ^ 2
      = ((x1 - y1) ^ 2 + (x2 - y2) ^ 2) / ((x1 ^ 2 + x2 ^ 2) * (y1 ^ 2 + y2 ^ 2)) := by
  field_simp
  ring

/-- One component of the special conformal transformation; `r = |x|²`, `β = |b|²`, `s = b·x`, and
`w2 = |w|²` for `w = x/r - b`. -/
theorem special_conformal (x b r s β w2 : ℝ) (hr : r ≠ 0) (hD : 1 - 2 * s + β * r ≠ 0)
    (hw : w2 = 1 / r - 2 * s / r + β) :
    (x / r - b) / w2 = (x - b * r) / (1 - 2 * s + β * r) := by
  have h : w2 = (1 - 2 * s + β * r) / r := by rw [hw]; field_simp
  rw [h]
  field_simp

theorem generator_count (d : ℝ) : d + d * (d - 1) / 2 + 1 + d = (d + 1) * (d + 2) / 2 := by ring

theorem generator_3_4 : ((3 : ℝ) + 1) * (3 + 2) / 2 = 10 ∧ ((4 : ℝ) + 1) * (4 + 2) / 2 = 15 := by norm_num

theorem cross_ratio_inversion (a b c1 d : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c1 ≠ 0) (hd : d ≠ 0)
    (h1 : a - c1 ≠ 0) (h2 : b - d ≠ 0) :
    ((1 / a - 1 / b) * (1 / c1 - 1 / d)) / ((1 / a - 1 / c1) * (1 / b - 1 / d))
      = ((a - b) * (c1 - d)) / ((a - c1) * (b - d)) := by
  have e1 : 1 / a - 1 / b = (b - a) / (a * b) := by field_simp
  have e2 : 1 / c1 - 1 / d = (d - c1) / (c1 * d) := by field_simp
  have e3 : 1 / a - 1 / c1 = (c1 - a) / (a * c1) := by field_simp
  have e4 : 1 / b - 1 / d = (d - b) / (b * d) := by field_simp
  have h1' : c1 - a ≠ 0 := fun h => h1 (by linarith)
  have h2' : d - b ≠ 0 := fun h => h2 (by linarith)
  rw [e1, e2, e3, e4, div_mul_div_comm, div_mul_div_comm, div_div_div_eq, div_eq_div_iff
    (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) (mul_ne_zero hc hd)) (mul_ne_zero h1' h2')) (mul_ne_zero h1 h2)]
  ring

theorem cross_ratio_example : ((1 - 2) * (3 - 5) / ((1 - 3) * (2 - 5)) : ℝ) = 1 / 3 ∧
    ((1 - 1 / 2) * (1 / 3 - 1 / 5) / ((1 - 1 / 3) * (1 / 2 - 1 / 5)) : ℝ) = 1 / 3 := by norm_num

/-- For a point of the sphere at angle with cosine `t`, let `s²` be its squared distance to the charge
(`s² = R² + d² - 2Rdt`) and `s'²` to the image. Then `s'² = (R/d)² s²`, so the potentials
`q/s` and `q R/(d s')` cancel. -/
theorem image_charge (R0 d t : ℝ) (hd : d ≠ 0) :
    R0 ^ 2 + (R0 ^ 2 / d) ^ 2 - 2 * R0 * (R0 ^ 2 / d) * t
      = (R0 / d) ^ 2 * (R0 ^ 2 + d ^ 2 - 2 * R0 * d * t) := by
  field_simp
  ring

theorem image_example : (1 / (2 - 1) - (1 / 2) / (1 - 1 / 2) : ℝ) = 0 ∧
    (1 / (2 + 1) - (1 / 2) / (1 + 1 / 2) : ℝ) = 0 ∧
    0.222 < ((1 / 2) / (2 - 1 / 2) ^ 2 : ℝ) ∧ ((1 / 2) / (2 - 1 / 2) ^ 2 : ℝ) < 0.223 := by norm_num

theorem inversion_example : ((0.3 - 0.2) ^ 2 + (0.1 - 0.4) ^ 2 : ℝ) = ((3 - 1) ^ 2 + (1 - 2) ^ 2) / (5 * 10) := by
  norm_num

theorem traceless (u p : ℝ) (h : -u + 3 * p = 0) : p = u / 3 := by linarith

/-- `u = u₀/a⁴`, `p = u/3`: the energy `u a³ = u₀/a` satisfies `d(u a³)/da = -p · 3a²`. -/
theorem radiation (u0 a : ℝ) (ha : a ≠ 0) :
    HasDerivAt (fun s : ℝ => u0 / s) (-(u0 / a ^ 4 / 3) * (3 * a ^ 2)) a := by
  have h := (hasDerivAt_const a u0).div (hasDerivAt_id a) ha
  refine h.congr_deriv ?_
  simp only [id]
  first | (field_simp; ring) | field_simp

/-! ## Critical exponent of a fluid -/

axiom alpha_SF6 : ℝ
axiom alpha_SF6_bar : (⟨0.0835, 0.1355⟩ : Bar).mem alpha_SF6

def alphaOf (D : ℝ) : ℝ := 2 - 3 * (1 / (3 - D))

theorem alpha_value : 0.110 < alphaOf 1.41263 ∧ alphaOf 1.41263 < 0.1102 := by
  unfold alphaOf; norm_num

theorem conformal_within_error_bar : (⟨0.0835, 0.1355⟩ : Bar).mem (alphaOf 1.41263) := by
  obtain ⟨h1, h2⟩ := alpha_value
  constructor
  · show (0.0835 : ℝ) ≤ _; linarith
  · show _ ≤ (0.1355 : ℝ); linarith

theorem mean_field_outside_error_bar : 0 < alpha_SF6 := by
  have h : (0.0835 : ℝ) ≤ alpha_SF6 := alpha_SF6_bar.1
  linarith

end

end WikiPhysics.ConformalSymmetry
