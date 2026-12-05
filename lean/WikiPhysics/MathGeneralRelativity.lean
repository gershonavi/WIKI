import WikiPhysics.Basic

/-!
# Mathematics of general relativity (המתמטיקה של תורת היחסות הכללית)

* Counting components in n = 4: a rank-2 tensor 16, symmetric 10, antisymmetric 6;
  connection n³ = 64, symmetric connection n²(n+1)/2 = 40; Riemann n²(n²−1)/12 = 20.
* The 2-sphere of radius a: Γ^θ_φφ = −sinθ cosθ, Γ^φ_θφ = cotθ, and
  R^θ_φθφ = ∂_θ Γ^θ_φφ − Γ^θ_φφ Γ^φ_θφ = sin²θ (Gaussian curvature 1/a²).
* Mercury: 6πGM/(c²a(1−e²)) per orbit, in arcsec per century, is 42.98″, inside the
  observed anomaly 43.11 ± 0.45″ (Clemence 1947); Newtonian gravity (0″) is excluded.
* Cassini (Bertotti, Iess, Tortora 2003): γ − 1 = (2.1 ± 2.3)×10⁻⁵. General relativity
  (γ = 1) is inside; a theory without space curvature (γ = 0) is excluded.
-/

namespace WikiPhysics.MathGeneralRelativity

open Real

theorem rank2 : 4 ^ 2 = 16 := by norm_num
theorem symmetric2 : 4 * (4 + 1) / 2 = 10 := by norm_num
theorem antisymmetric2 : 4 * (4 - 1) / 2 = 6 := by norm_num
theorem connection : 4 ^ 3 = 64 := by norm_num
theorem symmetric_connection : 4 ^ 2 * (4 + 1) / 2 = 40 := by norm_num
theorem riemann_components : 4 ^ 2 * (4 ^ 2 - 1) / 12 = 20 := by norm_num
theorem riemann_2d : 2 ^ 2 * (2 ^ 2 - 1) / 12 = 1 := by norm_num

/-- ∂_θ(−sinθ cosθ) = −(cos²θ − sin²θ). -/
theorem dGamma (θ : ℝ) :
    HasDerivAt (fun t => -(sin t * cos t)) (-(cos θ * cos θ - sin θ * sin θ)) θ := by
  have h := ((hasDerivAt_sin θ).mul (hasDerivAt_cos θ)).neg
  convert h using 1; ring

/-- The sphere's curvature component: −(cos² − sin²) − (−sin cos)(cos/sin) = sin². -/
theorem sphere_riemann (θ : ℝ) (hs : sin θ ≠ 0) :
    -(cos θ * cos θ - sin θ * sin θ) - (-(sin θ * cos θ)) * (cos θ / sin θ) = sin θ ^ 2 := by
  field_simp; ring

/-- Mercury's relativistic perihelion advance, arcsec per century:
6·GM/(c²a(1−e²)) · (36525/87.9691) · 648000 (the π of 2π·3 cancels against rad→arcsec). -/
noncomputable def mercury : ℝ :=
  6 * 1.32712440018e20 / (299792458 ^ 2 * 5.7909050e10 * (1 - 0.205630 ^ 2)) *
    (36525 / 87.9691) * 648000

theorem mercury_value : 42.97 < mercury ∧ mercury < 42.99 := by
  unfold mercury; constructor <;> norm_num

axiom mercuryObserved : ℝ
axiom mercuryObserved_bar : (pm 43.11 0.45).mem mercuryObserved

theorem gr_within_error_bar : (pm 43.11 0.45).mem mercury := by
  have h := mercury_value
  constructor <;> norm_num <;> linarith [h.1, h.2]

theorem newton_excluded : ¬ (pm 43.11 0.45).mem 0 := by
  rintro ⟨h1, _⟩; norm_num at h1

axiom gammaCassini : ℝ
axiom gammaCassini_bar : (pm (1 + 2.1e-5) 2.3e-5).mem gammaCassini

theorem gr_gamma_within_error_bar : (pm (1 + 2.1e-5) 2.3e-5).mem 1 := by
  constructor <;> norm_num

theorem no_space_curvature_excluded : ¬ (pm (1 + 2.1e-5) 2.3e-5).mem 0 := by
  rintro ⟨h1, _⟩; norm_num at h1

end WikiPhysics.MathGeneralRelativity
