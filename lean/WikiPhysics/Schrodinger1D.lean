import WikiPhysics.Basic

/-!
# One-dimensional stationary Schrödinger equation (משוואת שרדינגר הנייחת החד-ממדית)

**No experimental axiom**: the article states general theorems and worked examples.

Checks:
* `wronskian_const`: if `ψᵢ'' = q ψᵢ` (`q = 2m(V − E)/ħ²`, same for both), then
  `W' = ψ₁ψ₂'' − ψ₁''ψ₂ = 0`;
* `nondegenerate`: if `W = ψ₁ψ₂' − ψ₁'ψ₂ = 0` and `ψ₂ ≠ 0`, then the logarithmic
  derivatives agree (`ψ₁'/ψ₁ = ψ₂'/ψ₂` where `ψ₁ ≠ 0`);
* `delta_bound`: with `κ = mα/ħ²`, `E = −ħ²κ²/2m = −mα²/2ħ²`;
* `delta_transmission`: `t = 1/(1 + iβ)` gives `|t|² = 1/(1 + β²)`,
  `|r|² = β²/(1 + β²)`, and `R + T = 1`;
* `delta_numbers`: for an electron with `α = 1 eV·nm`, `ħ²/(mα)` lies between
  0.0761 and 0.0763 nm (inputs: `ħ`, `m_e` CODATA values);
* `well_count`: `z₀ = 2.5616` gives `2z₀/π` between 1 and 2 (two bound states).
-/

namespace WikiPhysics.Schrodinger1D

open WikiPhysics

theorem wronskian_const (p1 p2 p1'' p2'' q : ℝ) (h1 : p1'' = q * p1) (h2 : p2'' = q * p2) :
    p1 * p2'' - p1'' * p2 = 0 := by
  rw [h1, h2]; ring

theorem nondegenerate (p1 p2 d1 d2 : ℝ) (h1 : p1 ≠ 0) (h2 : p2 ≠ 0)
    (hW : p1 * d2 - d1 * p2 = 0) : d1 / p1 = d2 / p2 := by
  rw [div_eq_div_iff h1 h2]; linarith

theorem delta_bound (m α hb : ℝ) (hm : m ≠ 0) (hh : hb ≠ 0) :
    -(hb ^ 2 * (m * α / hb ^ 2) ^ 2 / (2 * m)) = -(m * α ^ 2 / (2 * hb ^ 2)) := by
  first | (field_simp; ring) | field_simp

theorem delta_transmission (β : ℝ) :
    Complex.normSq (1 / (1 + β * Complex.I)) = 1 / (1 + β ^ 2) ∧
    β ^ 2 / (1 + β ^ 2) + 1 / (1 + β ^ 2) = 1 := by
  have hpos : (0:ℝ) < 1 + β ^ 2 := by positivity
  constructor
  · rw [map_div₀, map_one, Complex.normSq_apply]
    first | (simp; ring) | simp
  · first | (field_simp; ring) | field_simp

theorem delta_numbers :
    0.0761e-9 < (1.054571817e-34:ℝ) ^ 2 / (9.1093837e-31 * (1.602176634e-19 * 1e-9)) ∧
    (1.054571817e-34:ℝ) ^ 2 / (9.1093837e-31 * (1.602176634e-19 * 1e-9)) < 0.0763e-9 := by
  constructor <;> norm_num

theorem well_count : 1 < 2 * 2.5616 / Real.pi ∧ 2 * 2.5616 / Real.pi < 2 := by
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  have hp : 0 < Real.pi := Real.pi_pos
  constructor
  · rw [lt_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; linarith

end WikiPhysics.Schrodinger1D
