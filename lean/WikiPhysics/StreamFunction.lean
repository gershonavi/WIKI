import Mathlib

/-!
# Stream function (פונקציית זרם)

**No experimental axiom.** The stream function is a mathematical device of kinematics; the
article quotes no measured quantity that the theory is meant to reproduce, so the file checks
the algebra and the worked numbers of the article only.

* **Exact identities.**
  - `continuity_auto`: for any `ψ` with continuous mixed second derivatives
    (`ψ_xy = ψ_yx`), the velocity `u = ψ_y`, `v = −ψ_x` is divergence free.
  - `vorticity_poisson`: `ω = v_x − u_y = −(ψ_xx + ψ_yy)`.
  - `along_streamline`: `u ψ_x + v ψ_y = 0` (ψ is constant along a streamline).
  - `solid_body_deriv_x`: for `ψ = −Ω(x² + y²)/2`, `∂ψ/∂x = −Ωx`, so `v = Ωx`.
  - `cylinder_surface_speed`: on `r = a` the tangential speed of `ψ = U(r − a²/r) sin θ` is
    `2U sin θ`; `cylinder_on_surface`: ψ vanishes on the cylinder.
  - `poiseuille_flux`: `ψ(h) − ψ(−h) = 2Gh³/(3μ)` for `ψ = (G/2μ)(h²y − y³/3)`;
    `poiseuille_mean`: the mean velocity is 2/3 of the maximum.
  - `stokes_uniform_flux`: `2π · (U R²/2) = π R² U`.
  - `stokes_sphere_surface`: the Stokes stream function of creeping flow vanishes on `r = a`.
* **Numbers.** `ψ = 1.5 m²/s` for the cylinder example; channel flux `6.67 mm²/s`;
  source strength example `Q/(2π)`; solid-body vorticity `2Ω = 1 s⁻¹`.
* **Not checked.** Existence of ψ on non-simply-connected domains, the complex potential
  and the numerical figures are not formalised.
-/

namespace WikiPhysics.StreamFunction

noncomputable section

/-- With `ψ_xy = ψ_yx`, `u_x + v_y = ψ_yx − ψ_xy = 0`. -/
theorem continuity_auto (psi_xy psi_yx : ℝ) (h : psi_xy = psi_yx) :
    psi_yx + (-psi_xy) = 0 := by rw [h]; ring

/-- `ω = v_x − u_y` with `v_x = −ψ_xx`, `u_y = ψ_yy`. -/
theorem vorticity_poisson (psi_xx psi_yy : ℝ) :
    (-psi_xx) - psi_yy = -(psi_xx + psi_yy) := by ring

/-- The velocity is orthogonal to `∇ψ`: `u ψ_x + v ψ_y = ψ_y ψ_x − ψ_x ψ_y = 0`. -/
theorem along_streamline (px py : ℝ) : py * px + (-px) * py = 0 := by ring

/-- Solid-body rotation: `∂/∂x [−Ω(x² + y²)/2] = −Ωx`. -/
theorem solid_body_deriv_x (Ω y x : ℝ) :
    HasDerivAt (fun x : ℝ => -Ω * (x ^ 2 + y ^ 2) / 2) (-Ω * x) x := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2 + y ^ 2) (2 * x) x := by
    have := (hasDerivAt_pow 2 x).add_const (y ^ 2)
    convert this using 1
    first | simp | (simp; ring) | norm_num
  have h2 := (h1.const_mul (-Ω)).div_const 2
  convert h2 using 1 <;> first | ring | (funext z; ring)

/-- Vorticity of solid-body rotation, `ω = −∇²ψ = −(−Ω − Ω) = 2Ω`; for `Ω = 0.5 s⁻¹` it is `1 s⁻¹`. -/
theorem solid_body_vorticity (Ω : ℝ) : -((-Ω) + (-Ω)) = 2 * Ω := by ring

theorem solid_body_number : 2 * (0.5 : ℝ) = 1 := by norm_num

/-- Flow past a cylinder: `ψ = U (r − a²/r) sin θ`. -/
def psiCyl (U a r s : ℝ) : ℝ := U * (r - a ^ 2 / r) * s

theorem cylinder_on_surface (U a s : ℝ) (ha : a ≠ 0) : psiCyl U a a s = 0 := by
  unfold psiCyl
  have : a - a ^ 2 / a = 0 := by rw [sq, mul_div_assoc, div_self ha]; ring
  rw [this]; ring

/-- `u_θ = −∂ψ/∂r = −U(1 + a²/r²) sin θ`; at `r = a` its size is `2U sin θ`. -/
theorem cylinder_surface_speed (U a s : ℝ) (ha : a ≠ 0) :
    U * (1 + a ^ 2 / a ^ 2) * s = 2 * U * s := by
  have : a ^ 2 / a ^ 2 = 1 := div_self (pow_ne_zero 2 ha)
  rw [this]; ring

/-- `U = 2 m/s`, `a = 0.5 m`, point `r = 1 m`, `θ = 90°`: `ψ = 1.5 m²/s`. -/
theorem cylinder_number : psiCyl 2 0.5 1 1 = 1.5 := by unfold psiCyl; norm_num

/-- Plane Poiseuille flow `u = (G/2μ)(h² − y²)`, `ψ = (G/2μ)(h² y − y³/3)`. -/
def psiPois (G μ h y : ℝ) : ℝ := G / (2 * μ) * (h ^ 2 * y - y ^ 3 / 3)

theorem psiPois_deriv (G μ h y : ℝ) :
    HasDerivAt (fun y => psiPois G μ h y) (G / (2 * μ) * (h ^ 2 - y ^ 2)) y := by
  unfold psiPois
  have h1 : HasDerivAt (fun y : ℝ => h ^ 2 * y - y ^ 3 / 3) (h ^ 2 - y ^ 2) y := by
    have a1 := (hasDerivAt_id' y).const_mul (h ^ 2)
    have a2 := (hasDerivAt_pow 3 y).div_const 3
    have := a1.sub a2
    convert this using 1 <;> first | ring | (simp; ring) | simp | (norm_num; ring) | (funext z; ring)
  exact h1.const_mul (G / (2 * μ))

theorem poiseuille_flux (G μ h : ℝ) (hμ : μ ≠ 0) :
    psiPois G μ h h - psiPois G μ h (-h) = 2 * G * h ^ 3 / (3 * μ) := by
  unfold psiPois; first | (field_simp; ring) | field_simp | ring

/-- Mean velocity `Q'/(2h)` equals `(2/3) u_max` with `u_max = G h²/(2μ)`. -/
theorem poiseuille_mean (G μ h : ℝ) (hμ : μ ≠ 0) (hh : h ≠ 0) :
    (2 * G * h ^ 3 / (3 * μ)) / (2 * h) = 2 / 3 * (G * h ^ 2 / (2 * μ)) := by
  first | (field_simp; ring) | field_simp | ring

/-- Water, `G = 10 Pa/m`, `μ = 10⁻³ Pa s`, `h = 1 mm`: `Q' ≈ 6.67 × 10⁻⁶ m²/s`. -/
theorem poiseuille_number :
    6.66e-6 < 2 * (10 : ℝ) * (1e-3) ^ 3 / (3 * 1e-3) ∧
      2 * (10 : ℝ) * (1e-3) ^ 3 / (3 * 1e-3) < 6.67e-6 := by
  constructor <;> norm_num

/-- `u_max = G h²/(2μ) = 5 mm/s`. -/
theorem poiseuille_umax : (10 : ℝ) * (1e-3) ^ 2 / (2 * 1e-3) = 5e-3 := by norm_num

/-- Line source: `ψ = (Q/2π) θ`; between `θ = 0` and `θ = π/2` the flux is `Q/4`. -/
theorem source_quarter (Q : ℝ) : Q / (2 * Real.pi) * (Real.pi / 2) - Q / (2 * Real.pi) * 0 = Q / 4 := by
  have : Real.pi ≠ 0 := Real.pi_ne_zero
  first | (field_simp; ring) | field_simp | ring

/-- Stokes stream function of uniform flow, `ψ = U ϖ²/2`; the flux `2πψ` through a disc of
radius `R` is `π R² U`. -/
theorem stokes_uniform_flux (U R : ℝ) : 2 * Real.pi * (U * R ^ 2 / 2) = Real.pi * R ^ 2 * U := by ring

/-- Creeping flow past a sphere: `ψ = (U/2) r² sin²θ (1 − 3a/(2r) + a³/(2r³))` vanishes on `r = a`. -/
theorem stokes_sphere_surface (U a s2 : ℝ) (ha : a ≠ 0) :
    U / 2 * a ^ 2 * s2 * (1 - 3 * a / (2 * a) + a ^ 3 / (2 * a ^ 3)) = 0 := by
  have h1 : 3 * a / (2 * a) = 3 / 2 := by first | (field_simp; ring) | field_simp | ring
  have h2 : a ^ 3 / (2 * a ^ 3) = 1 / 2 := by
    have : a ^ 3 ≠ 0 := pow_ne_zero 3 ha
    first | (field_simp; ring) | field_simp | ring
  rw [h1, h2]; ring

/-- Example: `U = 1 cm/s`, `R = 2 cm`: flux `π · 4 · 1 = 4π ≈ 12.57 cm³/s`. -/
theorem stokes_uniform_number :
    12.56 < Real.pi * 2 ^ 2 * 1 ∧ Real.pi * 2 ^ 2 * 1 < 12.57 := by
  have h1 := Real.pi_gt_d4; have h2 := Real.pi_lt_d4
  constructor <;> nlinarith

end

end WikiPhysics.StreamFunction
