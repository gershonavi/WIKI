import Mathlib

/-!
# Magnetic domain (תחום מגנטי)

What is checked (worked examples of the article, iron-like constants):
* `first_integral`: if `θ' = √(K/A)·sin θ` then `A θ'² = K sin² θ` (the first integral of the
  Euler–Lagrange equation of the Bloch wall).
* `integral_sin_zero_pi`: `∫₀^π sin θ dθ = 2`, hence `wall_energy_formula`: `2√(AK)·2 = 4√(AK)`.
* `wall_width_iron`: `δ = π√(A/K)` for `A = 2.1e-11 J/m`, `K = 4.8e4 J/m³` lies between 65 and 66 nm.
* `wall_energy_iron`: `σ = 4√(AK)` lies between 4.0 and 4.03 mJ/m².
* `kittel_table`: in the discrete Kittel estimate `π²/N + κN` with `κ = 1.1e-4`, the value at
  `N = 300` is below the values at `N = 200` and `N = 400`.
* `kittel_optimum`: `N*² = π²/κ` lies between 299² and 300².
* `stripe_balance`: if `D² = b/a` then `aD = b/D` (at the optimum the wall and magnetostatic
  energies are equal).
* `stripe_width_iron`: `D² = σL/(0.136 μ₀ M_s²)` for a 1 mm iron slab lies between (2.8 μm)² and
  (2.85 μm)².
* `single_domain_balance`: `(μ₀M²/12)(4/3)π r³ = σπr²` with `r = 9σ/(μ₀M²)`.
* `single_domain_iron`: `9σ/(μ₀M_s²)` lies between 9.5 nm and 10 nm.

**No experimental axiom.** The article's numbers are order-of-magnitude estimates of domain
structure from material constants; no single measured domain quantity is compared. The material
constants of iron (`A = 2.1e-11 J/m`, `K₁ = 4.8e4 J/m³`, `M_s = 1.71e6 A/m`) and the Kittel
parameter `κ = 1.1e-4` are inputs quoted from memory, and the stripe coefficient 0.136 is Kittel's
model value.
Not checked: the variational derivation itself, the magnetostatic energy of the stripe pattern,
and the figure.
-/

namespace WikiPhysics.MagneticDomain

noncomputable section

theorem first_integral (A K s x : ℝ) (hA : A ≠ 0) (hs : s ^ 2 = K / A) :
    A * (s * x) ^ 2 = K * x ^ 2 := by
  have : A * (s * x) ^ 2 = A * s ^ 2 * x ^ 2 := by ring
  rw [this, hs]
  first | (field_simp; ring) | field_simp

theorem integral_sin_zero_pi : ∫ x in (0 : ℝ)..Real.pi, Real.sin x = 2 := by
  rw [integral_sin, Real.cos_zero, Real.cos_pi]; norm_num

theorem wall_energy_formula (A K : ℝ) :
    2 * Real.sqrt (A * K) * (∫ x in (0 : ℝ)..Real.pi, Real.sin x) = 4 * Real.sqrt (A * K) := by
  rw [integral_sin_zero_pi]; ring

theorem wall_width_iron :
    (65e-9 : ℝ) < Real.pi * Real.sqrt (2.1e-11 / 4.8e4) ∧
      Real.pi * Real.sqrt (2.1e-11 / 4.8e4) < 66e-9 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have s1 : (2.09e-8 : ℝ) < Real.sqrt (2.1e-11 / 4.8e4) := by
    apply Real.lt_sqrt_of_sq_lt; norm_num
  have s2 : Real.sqrt (2.1e-11 / 4.8e4) < 2.095e-8 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have s0 : (0 : ℝ) ≤ Real.sqrt (2.1e-11 / 4.8e4) := Real.sqrt_nonneg _
  constructor
  · nlinarith [mul_lt_mul'' h1 s1 (by norm_num) (by norm_num)]
  · nlinarith [mul_lt_mul'' h2 s2 (Real.pi_pos.le) s0]

theorem wall_energy_iron :
    (4.0e-3 : ℝ) < 4 * Real.sqrt (2.1e-11 * 4.8e4) ∧ 4 * Real.sqrt (2.1e-11 * 4.8e4) < 4.03e-3 := by
  constructor
  · have : (1.0e-3 : ℝ) < Real.sqrt (2.1e-11 * 4.8e4) := by
      apply Real.lt_sqrt_of_sq_lt; norm_num
    linarith
  · have : Real.sqrt (2.1e-11 * 4.8e4) < 1.0075e-3 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith

theorem kittel_table :
    Real.pi ^ 2 / 300 + 1.1e-4 * 300 < Real.pi ^ 2 / 200 + 1.1e-4 * 200 ∧
      Real.pi ^ 2 / 300 + 1.1e-4 * 300 < Real.pi ^ 2 / 400 + 1.1e-4 * 400 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have p1 : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have p2 : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := pow_lt_pow_left₀ h2 (by positivity) (by norm_num)
  constructor <;> nlinarith

theorem kittel_optimum : (299 : ℝ) ^ 2 < Real.pi ^ 2 / 1.1e-4 ∧ Real.pi ^ 2 / 1.1e-4 < (300 : ℝ) ^ 2 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have p1 : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have p2 : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := pow_lt_pow_left₀ h2 (by positivity) (by norm_num)
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

theorem stripe_balance (a b D : ℝ) (ha : a ≠ 0) (hD : D ≠ 0) (h : D ^ 2 = b / a) :
    a * D = b / D := by
  have hb : b = a * D ^ 2 := by
    rw [h]
    first | (field_simp; ring) | field_simp
  rw [hb]
  first | (field_simp; ring) | field_simp

/-- μ₀ in N/A² (CODATA input). -/
def mu0 : ℝ := 1.25663706212e-6

theorem stripe_width_iron :
    (2.8e-6 : ℝ) ^ 2 < 4e-3 * 1e-3 / (0.136 * mu0 * (1.71e6) ^ 2) ∧
      4e-3 * 1e-3 / (0.136 * mu0 * (1.71e6) ^ 2) < (2.85e-6 : ℝ) ^ 2 := by
  unfold mu0; constructor <;> norm_num

theorem single_domain_balance (μ M σ : ℝ) (hμ : μ ≠ 0) (hM : M ≠ 0) :
    μ * M ^ 2 / 12 * (4 / 3) * Real.pi * (9 * σ / (μ * M ^ 2)) ^ 3
      = σ * Real.pi * (9 * σ / (μ * M ^ 2)) ^ 2 := by
  first | (field_simp; ring) | field_simp

theorem single_domain_iron :
    (9.5e-9 : ℝ) < 9 * 4e-3 / (mu0 * (1.71e6) ^ 2) ∧ 9 * 4e-3 / (mu0 * (1.71e6) ^ 2) < 10e-9 := by
  unfold mu0; constructor <;> norm_num

end

end WikiPhysics.MagneticDomain
