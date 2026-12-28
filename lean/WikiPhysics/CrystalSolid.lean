import WikiPhysics.Basic

/-!
# Crystal — גביש

* `salt_cell`: four ions of each kind in the cell of NaCl.
* `slit_sum`: the closed form of 1 + z + … + z^{N−1}, multiplied out, for N = 4; `peak_ratio`.
* `born_lande`: at the equilibrium distance the energy is −(A/r)(1 − 1/n).
* `octahedron_angle`: the cosine between (1,1,1) and (1,1,−1) is 1/3.
* `fibonacci_ratio`: a fixed point x = 1 + 1/x with x > 0 is (1 + √5)/2; `not_periodic`: that number is irrational, so no periodic chain has this ratio.
* `diamond_pressure`: 1.5 GPa.

**Experimental axiom**: N_A from the silicon-28 sphere AVO28-S5, 6.02214093(21)e23 /mol (arXiv:1010.2317, Table III, published standard uncertainty).
`avogadro_within_error_bar`: 8 M/(ρ a³), computed from the published molar mass, density and lattice parameter of this sphere, lies in the bar.
`avogadro_SI_within_error_bar`: so does the exact SI value of 2019 (the sphere measurements were among the inputs of that value, so this is a consistency check).

**Not checked:** the Madelung sum in three dimensions, the energies of polymorphs (textbook values), growth, uncertainty propagation from M, ρ, a.
-/

namespace WikiPhysics.CrystalSolid

noncomputable section

theorem salt_cell : (8 * (1 / 8) + 6 * (1 / 2) : ℚ) = 4 := by norm_num

theorem slit_sum (z : ℂ) : (1 + z + z ^ 2 + z ^ 3) * (z - 1) = z ^ 4 - 1 := by ring

theorem born_lande (A B r : ℝ) (n : ℕ) (hr : r ≠ 0) (hn : (n : ℝ) ≠ 0) (h : A / r ^ 2 = n * B / r ^ (n + 1)) :
    -A / r + B / r ^ n = -(A / r) * (1 - 1 / n) := by
  have hrn : r ^ n ≠ 0 := pow_ne_zero n hr
  have e : B / r ^ n = A / r / n := by
    rw [pow_succ r n] at h
    rw [div_eq_div_iff (pow_ne_zero 2 hr) (mul_ne_zero hrn hr)] at h
    rw [div_div, div_eq_div_iff hrn (mul_ne_zero hr hn)]
    have h2 : r * (B * (r * n) - A * r ^ n) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 hr
    · linarith
  rw [e]
  ring

theorem octahedron_angle : (1 * 1 + 1 * 1 + 1 * (-1) : ℝ) / (Real.sqrt 3 * Real.sqrt 3) = 1 / 3 := by
  rw [Real.mul_self_sqrt (by norm_num)]; norm_num

theorem fibonacci_ratio (x : ℝ) (hx : 0 < x) (h : x = 1 + 1 / x) : x = (1 + Real.sqrt 5) / 2 := by
  have h1 : x * x = x + 1 := by
    have h2 : x * (1 / x) = 1 := by rw [mul_one_div, div_self hx.ne']
    calc x * x = x * (1 + 1 / x) := by rw [← h]
      _ = x + 1 := by rw [mul_add, h2]; ring
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h6 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have h7 : (2 * x - 1 - Real.sqrt 5) * (2 * x - 1 + Real.sqrt 5) = 0 := by nlinarith
  rcases mul_eq_zero.mp h7 with h8 | h8
  · linarith
  · exfalso
    have : 1 < x := by
      have : 0 < 1 / x := by positivity
      linarith
    linarith

theorem not_periodic : Irrational (Real.sqrt 5) := by
  have := Nat.Prime.irrational_sqrt (show Nat.Prime 5 by norm_num)
  exact_mod_cast this

theorem diamond_pressure : (1.5e9 : ℝ) < 2900 / 1.88e-6 ∧ (2900 / 1.88e-6 : ℝ) < 1.55e9 := by
  constructor <;> norm_num

axiom NA_sphere : ℝ
/-- published standard uncertainty -/
axiom NA_sphere_bar : (pm 6.02214093e23 0.00000021e23).mem NA_sphere

theorem avogadro_within_error_bar :
    (pm 6.02214093e23 0.00000021e23).mem (8 * 27.97697017e-3 / (2320.070847 * (543.0996234e-12) ^ 3)) := by
  constructor <;> norm_num

theorem avogadro_SI_within_error_bar : (pm 6.02214093e23 0.00000021e23).mem NA := by
  unfold NA; constructor <;> norm_num

end

end WikiPhysics.CrystalSolid
