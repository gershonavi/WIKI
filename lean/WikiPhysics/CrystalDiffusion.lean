import WikiPhysics.Basic

/-!
# Diffusion in crystals (דיפוזיה בגבישים)

No experimental axiom. The textbook diffusion data (C in γ-Fe: D₀ = 2.3 × 10⁻⁵ m²/s,
Q = 148 kJ/mol; the resulting D(1273 K) ≈ 1.95 × 10⁻¹¹ m²/s) are input numbers.

Exact checks:
* random walk: two independent jumps `a`, `b` give `|a + b|² = |a|² + |b|² + 2 a·b`, so when
  the cross term averages to zero `⟨R²⟩ = N λ²`; and `⟨R²⟩ = 6 D t` with `N = Γ t` gives
  `D = Γ λ²/6`;
* fcc vacancy mechanism: 12 neighbours at `λ² = a²/2`: `(1/6)·12·(a²/2) = a²`;
* vacancy mechanism: `exp(−E_f/kT)·exp(−E_m/kT) = exp(−(E_f + E_m)/kT)`, so `Q = E_f + E_m`;
* Arrhenius ratio: `D(T₁)/D(T₂) = exp(−(Q/R)(1/T₁ − 1/T₂))`;
* Einstein relation `D = μ k_B T/q` and Nernst–Einstein conductivity `σ = n q² D/(k_B T)`;
* diffusion length for carburizing: `√(D t)` with `D = 1.95 × 10⁻¹¹ m²/s` and `t = 1 h`
  is between 0.264 and 0.265 mm.
-/

namespace WikiPhysics.CrystalDiffusion

open Real

theorem two_jumps (a1 a2 a3 b1 b2 b3 : ℝ) :
    (a1 + b1) ^ 2 + (a2 + b2) ^ 2 + (a3 + b3) ^ 2 =
      (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) + (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) + 2 * (a1 * b1 + a2 * b2 + a3 * b3) := by
  ring

theorem diffusion_coefficient (Γ lam t D : ℝ) (ht : t ≠ 0) (h : 6 * D * t = Γ * t * lam ^ 2) :
    D = Γ * lam ^ 2 / 6 := by
  have h2 : 6 * D = Γ * lam ^ 2 := by
    have := mul_right_cancel₀ ht (by linear_combination h : 6 * D * t = Γ * lam ^ 2 * t)
    exact this
  linarith

theorem fcc_vacancy (a : ℝ) : 1 / 6 * 12 * (a ^ 2 / 2) = a ^ 2 := by ring

theorem activation_energy (Ef Em kT : ℝ) :
    Real.exp (-Ef / kT) * Real.exp (-Em / kT) = Real.exp (-(Ef + Em) / kT) := by
  rw [← Real.exp_add]; congr 1; ring

theorem arrhenius_ratio (D0 Q R T1 T2 : ℝ) :
    D0 * Real.exp (-Q / (R * T1)) / (D0 * Real.exp (-Q / (R * T2))) =
      Real.exp (-(Q / R) * (1 / T1 - 1 / T2)) ∨ D0 = 0 := by
  by_cases hD : D0 = 0
  · right; exact hD
  · left
    rw [mul_div_mul_left _ _ hD, ← Real.exp_sub]
    congr 1
    ring

theorem nernst_einstein (n q μ kT : ℝ) (hkT : kT ≠ 0) :
    n * q * μ = n * q ^ 2 * (μ * kT / q) / kT ∨ q = 0 := by
  by_cases hq : q = 0
  · right; exact hq
  · left; field_simp

theorem carburizing_depth :
    0.264e-3 < Real.sqrt (1.95e-11 * 3600) ∧ Real.sqrt (1.95e-11 * 3600) < 0.265e-3 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

end WikiPhysics.CrystalDiffusion
