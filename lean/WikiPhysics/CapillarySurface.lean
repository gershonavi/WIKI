import WikiPhysics.Basic

/-!
# Capillary surface (משטח נימי)

**No experimental axiom.** The article is about the mathematical theory of capillary
surfaces; its numbers (Rayleigh's correction for a water column) are evaluations.

Exact checks of the article's derivations:
* `area_integrand_variation`: the first variation of the area integrand,
  `d/dε √(1 + (a + εb)²) |_{ε=0} = a b / √(1 + a²)` — the source of the operator
  `div(∇u/√(1+|∇u|²))`;
* `pressure_from_boundary_circle` / `_square`: integrating the zero-gravity equation over
  the cross-section fixes the mean curvature, `2H = |∂Ω| cosθ / |Ω|`: `2πr·c/(πr²) = 2c/r`
  for a circular tube and `4a·c/a² = 4c/a` for a square one;
* `concus_finn_square`: for a square corner (`α = π/4`) the Concus–Finn condition
  `α + θ < π/2` is `θ < π/4`;
* `meniscus_volume`: the liquid above the bottom of a hemispherical meniscus has volume
  `πr³ − (2/3)πr³ = πr³/3`, i.e. an equivalent column `r/3` (Laplace's correction);
* `rayleigh_correction_value`: water, `r = 0.5 mm`: `a²/r − r/3 ∈ (0.02955, 0.02956)` m
  with `a² = 2γ/(ρg) = 1.4861·10⁻⁵ m²`.
-/

namespace WikiPhysics.CapillarySurface

theorem area_integrand_variation (a b : ℝ) :
    HasDerivAt (fun ε : ℝ => Real.sqrt (1 + (a + ε * b) ^ 2)) (a * b / Real.sqrt (1 + a ^ 2)) 0 := by
  have hpos : (0:ℝ) < 1 + (a + 0 * b) ^ 2 := by positivity
  have h1 : HasDerivAt (fun ε : ℝ => 1 + (a + ε * b) ^ 2) (2 * (a + 0 * b) * b) 0 := by
    have h2 : HasDerivAt (fun ε : ℝ => a + ε * b) b 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const b).const_add a
    have h3 := h2.pow 2
    have h4 := h3.const_add 1
    convert h4 using 1
    simp
  have h5 := h1.sqrt hpos.ne'
  convert h5 using 1
  simp
  field_simp
  try ring

theorem pressure_from_boundary_circle (r c : ℝ) (hr : r ≠ 0) :
    2 * Real.pi * r * c / (Real.pi * r ^ 2) = 2 * c / r := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  try ring

theorem pressure_from_boundary_square (a c : ℝ) (ha : a ≠ 0) :
    4 * a * c / a ^ 2 = 4 * c / a := by
  field_simp
  try ring

theorem concus_finn_square (θ : ℝ) : Real.pi / 4 + θ < Real.pi / 2 ↔ θ < Real.pi / 4 := by
  constructor <;> intro h <;> linarith

theorem meniscus_volume (r : ℝ) (hr : r ≠ 0) :
    (Real.pi * r ^ 3 - 2 / 3 * Real.pi * r ^ 3) / (Real.pi * r ^ 2) = r / 3 := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

theorem rayleigh_correction_value :
    (0.02955:ℝ) < 1.4861e-5 / 5e-4 - 5e-4 / 3 ∧ (1.4861e-5:ℝ) / 5e-4 - 5e-4 / 3 < 0.02956 := by
  constructor <;> norm_num

end WikiPhysics.CapillarySurface
