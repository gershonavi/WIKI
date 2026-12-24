import WikiPhysics.Basic

/-!
# Constitutional supercooling — the Tiller–Rutter–Jackson–Chalmers criterion

* Axiom (typical liquid-metal value; the bar is ours): solute diffusivity in the melt
  D = (1.0 ± 0.2) × 10⁻⁵ cm²/s.
* Theory: steady state, C(x) = C₀ + C₀(1 − k)/k · e^{−xV/D}; liquidus T_L = T₀ − |m| C;
  supercooling ahead of a planar front is absent iff G ≥ |m| C₀ (1 − k) V / (k D), i.e.
  V ≤ V_c = k G D / (|m| (1 − k) C₀).
* Worked example (illustrative parameters k = 0.1, G = 50 K/cm, |m| = 5 K per %, C₀ = 0.1 %):
  V_c ∈ [0.88, 1.34] × 10⁻⁴ cm/s — propagation of our D bar only.
* Weak exclusion (model-internal): pulling at V = 10⁻³ cm/s is above V_c, so the planar front is
  constitutionally supercooled (B < 1).
* Algebra: the steady profile solves D C'' + V C' = 0 and satisfies the interface condition
  C(0) = C₀/k; diffusion time r²/D for r = 1 cm is 10⁵ s.
-/

namespace WikiPhysics.ConstitutionalSupercooling

def diffusivity : Bar := ⟨1.0e-5 - 0.2e-5, 1.0e-5 + 0.2e-5⟩

axiom D : ℝ
axiom D_measured : diffusivity.mem D

noncomputable def Vc (k G d m C₀ : ℝ) : ℝ := k * G * d / (m * (1 - k) * C₀)

theorem Vc_within (d : ℝ) (hd : diffusivity.mem d) :
    (0.88e-4 : ℝ) ≤ Vc 0.1 50 d 5 0.1 ∧ Vc 0.1 50 d 5 0.1 ≤ (1.34e-4 : ℝ) := by
  obtain ⟨h1, h2⟩ := hd
  have h1' : (1.0e-5 - 0.2e-5 : ℝ) ≤ d := h1
  have h2' : d ≤ (1.0e-5 + 0.2e-5 : ℝ) := h2
  unfold Vc
  constructor
  · rw [le_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_le_iff₀ (by norm_num)]; nlinarith

theorem fast_pulling_supercooled (d : ℝ) (hd : diffusivity.mem d) : Vc 0.1 50 d 5 0.1 < 1e-3 := by
  have := (Vc_within d hd).2; linarith

/-- The steady profile solves D C'' + V C' = 0: with C = A₁ + A₂ e^{−xV/D},
C' = −(V/D) A₂ e^{…}, C'' = (V/D)² A₂ e^{…}. -/
theorem profile_ode (d v A₂ E : ℝ) (hd : d ≠ 0) :
    d * ((v / d) ^ 2 * A₂ * E) + v * (-(v / d) * A₂ * E) = 0 := by
  field_simp <;> ring

theorem interface_value (C₀ k : ℝ) (hk : k ≠ 0) : C₀ + C₀ * (1 - k) / k = C₀ / k := by
  field_simp <;> ring

theorem diffusion_time : (1 : ℝ) ^ 2 / 1e-5 = 1e5 := by norm_num

end WikiPhysics.ConstitutionalSupercooling
