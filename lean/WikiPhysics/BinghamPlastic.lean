import WikiPhysics.Basic

/-!
# Bingham plastic — laminar pipe flow and the Buckingham–Reiner equation

Constitutive law: no flow for τ < τ₀, and ∂u/∂y = (τ − τ₀)/μ_p for τ ≥ τ₀.
In a pipe the shear stress grows linearly with radius, τ = τ_w r/R, so a central plug of radius
φR with φ = τ₀/τ_w moves as a solid. Integrating the profile gives Buckingham's flow rate
64/(f Re) = 1 − (4/3)φ + (1/3)φ⁴, with φ = 8 He/(f Re²) (f Darcy, Re = ρVD/μ_p, He = ρD²τ₀/μ_p²).

* No experimental axiom: the article uses no measured value with an error bar. Everything is the
  algebra of the model and the arithmetic of a worked example.
* `buckingham_reiner`: Buckingham's equation implies the Buckingham–Reiner polynomial
  3f⁴Re⁸ = 192f³Re⁷ + 32f³Re⁶He − 4096He⁴, i.e. f = (64/Re)[1 + He/(6Re) − (64/3)He⁴/(f³Re⁷)].
* `fanning_form`: with f = 4F (Fanning), the same polynomial is 768 Re⁸ (F⁴ − K₁F³ − K₂) with
  K₁ = 16/Re + 16He/(6Re²) and K₂ = −16He⁴/(3Re⁸): the Danish–Kumar coefficients are for the
  Fanning factor.
* `mud_numbers`: ρ = 1200 kg/m³, V = 1 m/s, D = 0.1 m, μ_p = 0.03 Pa s, τ₀ = 10 Pa give Re = 4000
  and He = 400000/3.
* `mud_root`: the Buckingham–Reiner polynomial changes sign between f = 0.0978 and 0.0980, so the
  friction factor is about 0.0979 (the Newtonian value 64/Re is 0.016).
* `plug_profile`: the velocity profile (1 − x²) − 2φ(1 − x) equals (1 − φ)² at the plug edge x = φ
  and has zero slope there.
-/

namespace WikiPhysics.BinghamPlastic

theorem buckingham_reiner (f Re He φ : ℝ)
    (hφ : φ * f * Re ^ 2 = 8 * He)
    (hB : 192 = f * Re * (3 - 4 * φ + φ ^ 4)) :
    3 * f ^ 4 * Re ^ 8 = 192 * f ^ 3 * Re ^ 7 + 32 * f ^ 3 * Re ^ 6 * He - 4096 * He ^ 4 := by
  linear_combination (-(f ^ 3 * Re ^ 7)) * hB +
    (4 * f ^ 3 * Re ^ 6 - (φ * f * Re ^ 2 + 8 * He) * ((φ * f * Re ^ 2) ^ 2 + (8 * He) ^ 2)) * hφ

theorem fanning_form (F Re He : ℝ) :
    3 * (4 * F) ^ 4 * Re ^ 8 - (192 * (4 * F) ^ 3 * Re ^ 7 + 32 * (4 * F) ^ 3 * Re ^ 6 * He
      - 4096 * He ^ 4) =
    768 * (Re ^ 8 * F ^ 4 - (16 * Re ^ 7 + 16 / 6 * He * Re ^ 6) * F ^ 3 + 16 / 3 * He ^ 4) := by
  ring

theorem mud_numbers :
    (1200 : ℝ) * 1 * 0.1 / 0.03 = 4000 ∧ (1200 : ℝ) * 0.1 ^ 2 * 10 / 0.03 ^ 2 = 400000 / 3 := by
  norm_num

noncomputable def brPoly (f Re He : ℝ) : ℝ :=
  3 * f ^ 4 * Re ^ 8 - 192 * f ^ 3 * Re ^ 7 - 32 * f ^ 3 * Re ^ 6 * He + 4096 * He ^ 4

theorem mud_root : brPoly 0.0978 4000 (400000 / 3) < 0 ∧ 0 < brPoly 0.0980 4000 (400000 / 3) := by
  unfold brPoly; norm_num

theorem plug_profile (φ : ℝ) :
    (1 - φ ^ 2) - 2 * φ * (1 - φ) = (1 - φ) ^ 2 ∧ -2 * φ + 2 * φ = 0 := by
  constructor <;> ring

end WikiPhysics.BinghamPlastic
