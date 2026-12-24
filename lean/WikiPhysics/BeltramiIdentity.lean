import WikiPhysics.Basic

/-!
# Beltrami identity — the cycloid and the catenary satisfy their first integrals
(exact, no experiment)

The Beltrami identity is a theorem of the calculus of variations, so the file has **no
experimental axiom**; it checks the closed-form solutions quoted in the article.

* `cycloid_first_integral`: on the cycloid x = A(φ − sin φ), y = A(1 − cos φ) the slope is
  y' = sin φ/(1 − cos φ), and y(1 + y'²) = 2A for every φ with cos φ ≠ 1 — the brachistochrone
  first integral with 1/C² = 2A.
* `catenary_first_integral`: for y = a cosh(x/a) (a > 0), y/√(1 + y'²) = a, the catenary first
  integral (with λ = 0).
* `brachistochrone_beats_line`: from (0,0) to (πA, 2A) with A = 1 m and g = 9.81 m/s² the cycloid
  takes π√(A/g) ≈ 1.003 s, less than the straight line, √(2ℓ/(g sin θ)) with ℓ² = π² + 4 and
  sin θ = 2/ℓ, which is above 1.18 s (squares compared, π bounds).
-/

namespace WikiPhysics.BeltramiIdentity

theorem cycloid_first_integral (A φ : ℝ) (h : Real.cos φ ≠ 1) :
    A * (1 - Real.cos φ) * (1 + (Real.sin φ / (1 - Real.cos φ)) ^ 2) = 2 * A := by
  have h1 : 1 - Real.cos φ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have hs2 : Real.sin φ ^ 2 = (1 - Real.cos φ) * (1 + Real.cos φ) := by
    nlinarith [Real.sin_sq_add_cos_sq φ]
  rw [div_pow, hs2]
  field_simp
  ring

theorem catenary_first_integral (a x : ℝ) (ha : 0 < a) :
    a * Real.cosh (x / a) / Real.sqrt (1 + Real.sinh (x / a) ^ 2) = a := by
  have hc : 0 < Real.cosh (x / a) := Real.cosh_pos _
  have h2 : 1 + Real.sinh (x / a) ^ 2 = Real.cosh (x / a) ^ 2 := by
    rw [Real.cosh_sq]; ring
  rw [h2, Real.sqrt_sq hc.le]
  field_simp

/-- Squared times: cycloid (π²/g) against the line (2ℓ/(g·2/ℓ) = ℓ²/g = (π² + 4)/g). -/
theorem brachistochrone_beats_line :
    Real.pi ^ 2 / 9.81 < 1.007 ^ 2 ∧ (1.18 : ℝ) ^ 2 < (Real.pi ^ 2 + 4) / 9.81 := by
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  constructor
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith

end WikiPhysics.BeltramiIdentity
