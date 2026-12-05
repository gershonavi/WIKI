import WikiPhysics.Basic

/-!
# תוצר דעיכה — Bateman equations and the uranium series

* Two-member chain: with `N₁ = N₀ e^{−λ₁t}` and
  `N₂ = λ₁N₀/(λ₂−λ₁)·(e^{−λ₁t} − e^{−λ₂t})`, the daughter obeys `N₂' = λ₁N₁ − λ₂N₂`.
* Daughter activity peaks where `λ₁e^{−λ₁t} = λ₂e^{−λ₂t}`, i.e. `t* = ln(λ₂/λ₁)/(λ₂−λ₁)`.
* Transient equilibrium ⁹⁹Mo→⁹⁹ᵐTc: activity ratio `T₁/(T₁−T₂) = 65.94/(65.94−6.0067) ≈ 1.100`.
* ²³⁸U → ²⁰⁶Pb takes exactly 8 α and 6 β⁻ decays (mass number and charge bookkeeping).
* One gram of ²²⁶Ra (`T½ = 1600 y`) has activity `≈ 3.66·10¹⁰ Bq ≈ 0.99 Ci`.
-/

namespace WikiPhysics.DecayProduct
open WikiPhysics

/-- Daughter population in a two-member chain. -/
noncomputable def N₂ (N₀ l₁ l₂ t : ℝ) : ℝ :=
  l₁ * N₀ / (l₂ - l₁) * (Real.exp (-l₁ * t) - Real.exp (-l₂ * t))

theorem bateman (N₀ l₁ l₂ t : ℝ) (h : l₂ ≠ l₁) :
    HasDerivAt (fun s => N₂ N₀ l₁ l₂ s)
      (l₁ * (N₀ * Real.exp (-l₁ * t)) - l₂ * N₂ N₀ l₁ l₂ t) t := by
  have h1 : HasDerivAt (fun s => Real.exp (-l₁ * s)) (Real.exp (-l₁ * t) * (-l₁)) t := by
    have := ((hasDerivAt_id' t).const_mul (-l₁)).exp
    simpa using this
  have h2 : HasDerivAt (fun s => Real.exp (-l₂ * s)) (Real.exp (-l₂ * t) * (-l₂)) t := by
    have := ((hasDerivAt_id' t).const_mul (-l₂)).exp
    simpa using this
  have hd : l₂ - l₁ ≠ 0 := sub_ne_zero.mpr h
  have := (h1.sub h2).const_mul (l₁ * N₀ / (l₂ - l₁))
  unfold N₂
  refine this.congr_deriv ?_
  field_simp <;> ring

/-- Time of maximum daughter activity: at `t* = ln(λ₂/λ₁)/(λ₂−λ₁)` the two exponential terms balance. -/
theorem peak (l₁ l₂ : ℝ) (h1 : 0 < l₁) (h2 : 0 < l₂) (h : l₁ ≠ l₂) :
    l₁ * Real.exp (-l₁ * (Real.log (l₂ / l₁) / (l₂ - l₁))) =
      l₂ * Real.exp (-l₂ * (Real.log (l₂ / l₁) / (l₂ - l₁))) := by
  set t := Real.log (l₂ / l₁) / (l₂ - l₁) with ht
  have hd : l₂ - l₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have key : Real.exp ((l₂ - l₁) * t) = l₂ / l₁ := by
    have : (l₂ - l₁) * t = Real.log (l₂ / l₁) := by
      rw [ht]; field_simp
    rw [this, Real.exp_log (div_pos h2 h1)]
  have e : Real.exp (-l₁ * t) = Real.exp (-l₂ * t) * Real.exp ((l₂ - l₁) * t) := by
    rw [← Real.exp_add]; ring_nf
  rw [e, key]
  field_simp <;> ring

/-- Transient-equilibrium activity ratio for ⁹⁹Mo/⁹⁹ᵐTc (before branching). -/
theorem mo_tc_ratio : (1.100 : ℝ) < 65.94 / (65.94 - 6.0067) ∧ (65.94 / (65.94 - 6.0067) : ℝ) < 1.101 := by
  constructor <;> norm_num

/-- Uranium series bookkeeping: `a` alpha and `b` beta-minus decays. -/
theorem uranium_series (a b : ℤ) (hA : 238 - 4 * a = 206) (hZ : 92 - 2 * a + b = 82) :
    a = 8 ∧ b = 6 := by
  constructor <;> omega

/-- Activity of one gram of radium-226 (Bq), with `ln 2` bounds from Mathlib. -/
theorem radium_gram :
    (3.65e10 : ℝ) < Real.log 2 / (1600 * 3.15576e7) * (6.02214076e23 / 226.0254) ∧
    Real.log 2 / (1600 * 3.15576e7) * (6.02214076e23 / 226.0254) < (3.66e10 : ℝ) := by
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  constructor <;> nlinarith

end WikiPhysics.DecayProduct
