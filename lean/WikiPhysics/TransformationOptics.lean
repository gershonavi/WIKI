import WikiPhysics.Basic

/-!
# Transformation optics — Fresnel drag as a moving-medium transformation, and the cloak numbers

* Experimental axiom: Michelson & Morley 1886, Fresnel drag coefficient in moving water:
  f = 0.434 ± 0.02.
* Theory: relativistic velocity addition in a medium of index n gives f = 1 − 1/n²; n = 1.333 → 0.4372 — inside.
* Excluded: full drag (f = 1, light carried with the water) and no drag (f = 0, stationary aether).
* Worked numbers: slab compression (ε' = diag(s, 1/s, 1/s)), the 2006 Schurig cloak ε_z = (b/(b−a))²,
  rim μ_r, wavelength at 8.5 GHz, Luneburg lens centre index √2.
-/

namespace WikiPhysics.TransformationOptics

/-- Michelson & Morley 1886: f = 0.434 ± 0.02. -/
axiom f_drag : ℝ
axiom f_drag_measured : (pm 0.434 0.02).mem f_drag

theorem fresnel_within_error_bar : (pm 0.434 0.02).mem (1 - 1 / 1.333 ^ 2) := by
  constructor <;> norm_num

theorem full_drag_excluded : ¬ (pm 0.434 0.02).mem 1 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem no_drag_excluded : ¬ (pm 0.434 0.02).mem 0 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Relativistic addition, first order in v: (c/n + v)/(1 + v/(nc)) ≈ c/n + v(1 − 1/n²). -/
theorem drag_first_order (n c v : ℝ) (hn : n ≠ 0) (hc : c ≠ 0) :
    (c / n + v) - (c / n + v * (1 - 1 / n ^ 2)) * (1 + v / (n * c)) = -(v ^ 2 / (n * c)) * (1 - 1 / n ^ 2) := by
  field_simp; ring

/-- Slab compression x' = s x: ε' = Λ ε Λᵀ / det Λ with Λ = diag(s,1,1): ε'_xx = s, ε'_yy = ε'_zz = 1/s. -/
theorem slab (s : ℝ) (hs : s ≠ 0) : s * s / s = s ∧ 1 * 1 / s = 1 / s ∧ Real.sqrt ((1 / 0.5) * (1 / 0.5)) = (2 : ℝ) := by
  refine ⟨by field_simp, by ring, ?_⟩
  rw [show (1 / 0.5 : ℝ) * (1 / 0.5) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem schurig_eps_z : 3.43 < ((58.9 : ℝ) / 31.8) ^ 2 ∧ ((58.9 : ℝ) / 31.8) ^ 2 < 3.432 ∧
    0.2914 < ((31.8 : ℝ) / 58.9) ^ 2 ∧ ((31.8 : ℝ) / 58.9) ^ 2 < 0.2916 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Reduced cloak parameters keep ε_z μ_θ = (b/(b−a))². -/
theorem cloak_product (a b r : ℝ) (hr : r ≠ 0) (hra : r - a ≠ 0) :
    (b / (b - a)) ^ 2 * ((r - a) / r) * (r / (r - a)) = (b / (b - a)) ^ 2 := by
  field_simp

theorem wavelength_8_5GHz : 0.03526 < c / 8.5e9 ∧ c / 8.5e9 < 0.03528 := by
  unfold c; constructor <;> norm_num

theorem luneburg_centre : Real.sqrt (2 - 0 ^ 2 / 1 ^ 2) = Real.sqrt 2 := by norm_num

end WikiPhysics.TransformationOptics
