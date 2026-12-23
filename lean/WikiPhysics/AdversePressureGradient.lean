import WikiPhysics.Basic

/-!
# Adverse pressure gradient — diffuser pressure rise, Thwaites separation, golf-ball Reynolds number

* Experimental axiom: dynamic viscosity of air at 20 °C and 0.1 MPa, μ = 18.2 ± 0.2 µPa s
  (Lemmon & Jacobsen, Int. J. Thermophys. 25, 21 (2004), stated uncertainty about 1 %).
* Propagated bar: a golf ball (D = 42.67 mm) at 70 m/s in air of density 1.204 kg/m³ has
  Re = ρvD/μ between 1.95·10⁵ and 2.00·10⁵ for every μ in the bar, below the drag-crisis value
  ≈ 3·10⁵ of a smooth sphere. This propagates the axiom's bar and is used to explain why dimples
  (which trip transition at lower Re) matter; it is not a test of boundary-layer theory.
* Theory (algebra): at the wall the boundary-layer equation gives μ ∂²u/∂y² = dp/dx, so an adverse
  gradient makes the near-wall profile curvature positive. Bernoulli in a diffuser with area ratio 2
  gives C_p = 1 − (1/2)² = 3/4; for 30 m/s air that is a pressure rise of 406.35 Pa.
* Thwaites for U_e = U₀(1 − ξ): λ = −0.075 [(1 − ξ)⁻⁶ − 1] reaches −0.09 when (1 − ξ)⁶ = 1/2.2,
  i.e. ξ ≈ 0.123 (0.8768⁶ ≈ 0.4544 ≈ 1/2.2), close to Howarth's exact 0.120.
-/

namespace WikiPhysics.AdversePressureGradient

def airViscosity : Bar := ⟨18.2e-6 - 0.2e-6, 18.2e-6 + 0.2e-6⟩

axiom mu : ℝ
axiom mu_measured : airViscosity.mem mu

theorem golf_reynolds (m : ℝ) (hm : airViscosity.mem m) :
    (1.95e5 : ℝ) ≤ 1.204 * 70 * 0.04267 / m ∧ 1.204 * 70 * 0.04267 / m ≤ (2.00e5 : ℝ) := by
  obtain ⟨h1, h2⟩ := hm
  have h1' : (18.2e-6 - 0.2e-6 : ℝ) ≤ m := h1
  have h2' : m ≤ (18.2e-6 + 0.2e-6 : ℝ) := h2
  have hpos : (0 : ℝ) < m := by linarith
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith

theorem golf_below_crisis (m : ℝ) (hm : airViscosity.mem m) :
    1.204 * 70 * 0.04267 / m < (3e5 : ℝ) := by
  have := (golf_reynolds m hm).2
  linarith

theorem measured_golf_reynolds :
    (1.95e5 : ℝ) ≤ 1.204 * 70 * 0.04267 / mu ∧ 1.204 * 70 * 0.04267 / mu ≤ (2.00e5 : ℝ) :=
  golf_reynolds _ mu_measured

/-- Wall compatibility: with u = v = 0 at the wall, 0 = −dp/dx + μ u_yy. -/
theorem wall_curvature (dpdx μ uyy : ℝ) (hμ : 0 < μ) (h : 0 = -dpdx + μ * uyy)
    (hadv : 0 < dpdx) : 0 < uyy := by
  have : μ * uyy = dpdx := by linarith
  by_contra hc
  push_neg at hc
  have : μ * uyy ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hμ.le hc
  linarith

theorem diffuser_cp : (1 : ℝ) - (1 / 2) ^ 2 = 3 / 4 := by norm_num

theorem diffuser_pressure_rise : (1 / 2 : ℝ) * 1.204 * 30 ^ 2 * (3 / 4) = 406.35 := by norm_num

theorem thwaites_separation :
    (0.4543 : ℝ) ≤ (1 - 0.1232) ^ 6 ∧ ((1 : ℝ) - 0.1232) ^ 6 ≤ 0.4547 ∧
    (0.4543 : ℝ) ≤ 1 / 2.2 ∧ (1 / 2.2 : ℝ) ≤ 0.4547 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem thwaites_lambda_at_criterion :
    (-0.075 : ℝ) * (2.2 - 1) = -0.09 := by norm_num

end WikiPhysics.AdversePressureGradient
