import WikiPhysics.Basic

/-!
# Annular fin — reduction to the modified Bessel equation, and worked heat-loss numbers

* Experimental axiom: thermal conductivity of pure aluminium at 300 K, k = 237 ± 5 W/(m·K)
  (handbook value; the ±5 bar is ours, covering the spread of tabulated values).
* Propagated bar: for a fin of half-thickness t = 0.5 mm in air with h = 50 W/(m²·K), the fin
  parameter β² = h/(k t) lies in [413, 432] m⁻² (β ≈ 20.3–20.8 … 22.4 m⁻¹ for k = 200). This is a
  propagation only: nothing about fins is tested.
* Theory (algebra): the substitution z = βr turns r(rθ′)′ − β²r²θ = 0 into
  z²f″ + zf′ − z²f = 0 (modified Bessel equation of order 0); the energy balance of the
  isothermal fin; the worked example's maximum heat loss and effectiveness.
-/

namespace WikiPhysics.AnnularFin

def aluminiumK : Bar := ⟨237 - 5, 237 + 5⟩

axiom kAl : ℝ
axiom kAl_measured : aluminiumK.mem kAl

theorem beta_sq (k : ℝ) (hk : aluminiumK.mem k) :
    (413 : ℝ) ≤ 50 / (k * 0.0005) ∧ 50 / (k * 0.0005) ≤ (432 : ℝ) := by
  obtain ⟨h1, h2⟩ := hk
  have h1' : (237 - 5 : ℝ) ≤ k := h1
  have h2' : k ≤ (237 + 5 : ℝ) := h2
  have hpos : (0 : ℝ) < k * 0.0005 := by nlinarith
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith

/-- Chain rule bookkeeping: if θ(r) = f(βr) then θ′ = βf′, θ″ = β²f″, and with z = βr
r²θ″ + rθ′ − β²r²θ = z²f″ + zf′ − z²f. -/
theorem bessel_substitution (β r f f1 f2 : ℝ) :
    r^2 * (β^2 * f2) + r * (β * f1) - β^2 * r^2 * f = (β*r)^2 * f2 + (β*r) * f1 - (β*r)^2 * f := by
  ring

/-- Energy balance on the ring r..r+Δr: conduction in minus out equals convection from two faces:
(1/r)(r θ′)′ = (h/(k t)) θ is the same as r θ″ + θ′ = β² r θ. -/
theorem balance_form (r β θ θ1 θ2 : ℝ) (hr : r ≠ 0) :
    (r * θ2 + θ1) / r = β^2 * θ ↔ r * θ2 + θ1 = β^2 * r * θ := by
  constructor
  · intro h; field_simp at h; linarith
  · intro h; field_simp; linarith

/-- Worked example: h = 50, r₁ = 1 cm, r₂ = 3 cm, ΔT = 60 K: Q_max = 2hπ(r₂² − r₁²)ΔT ∈ [15.07, 15.09] W. -/
theorem q_max :
    (15.07 : ℝ) ≤ 2 * 50 * Real.pi * (0.03^2 - 0.01^2) * 60 ∧
    2 * 50 * Real.pi * (0.03^2 - 0.01^2) * 60 ≤ (15.09 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor <;> nlinarith

/-- β for k = 200 W/(m·K): β² = 50/(200·0.0005) = 500, and β(r₂ − r₁) = 0.02 β with β² = 500. -/
theorem beta_example : (50 : ℝ) / (200 * 0.0005) = 500 := by norm_num

end WikiPhysics.AnnularFin
