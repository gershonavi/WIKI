import WikiPhysics.Basic

/-!
# Central charge (מטען מרכזי)

**No experimental axiom.** The article's numerical example (the Casimir energy of a free-fermion
XX chain, from which `c ≈ 1.008` is fitted) is a numerical calculation, not a measurement.
Exact checks:
* the Virasoro cocycle `A(m) = m(m² − 1)` is odd, vanishes for `m = −1, 0, 1` (the `sl(2)`
  subalgebra is not extended), and satisfies the 2-cocycle (Jacobi) condition
  `(m − n)A(k) + (n − k)A(m) + (k − m)A(n) = 0` whenever `m + n + k = 0`;
* Bargmann's central charge of the Galilei algebra: with `[X, P] = i` and `K = tP − mX`,
  `[K, P] = −m[X, P]`, a multiple of the identity (bilinearity, shown on scalars);
* Gauss sums `(1/D) Σ d_a² θ_a = e^{2πi c/8}`: toric code `(1 + 1 + 1 − 1)/2 = 1` (c = 0);
  semion `(1 + i)/√2 = e^{iπ/4}` (c = 1); Ising `(1 + 2e^{iπ/8} − 1)/2 = e^{iπ/8}` (c = 1/2);
* the Casimir coefficient `π v c/6` for `v = 2`, `c = 1` lies between 1.047 and 1.048.
-/

namespace WikiPhysics.CentralCharge

open Complex

def A (m : ℤ) : ℤ := m * (m ^ 2 - 1)

theorem A_odd (m : ℤ) : A (-m) = -A m := by unfold A; ring
theorem A_sl2 : A (-1) = 0 ∧ A 0 = 0 ∧ A 1 = 0 := by unfold A; decide

theorem cocycle (m n : ℤ) :
    (m - n) * A (-m - n) + (n - (-m - n)) * A m + ((-m - n) - m) * A n = 0 := by
  unfold A; ring

theorem bargmann (t m XP PP : ℂ) (hPP : PP = 0) :
    (t * PP - m * XP) = -m * XP := by rw [hPP]; ring

theorem toric_code : ((1:ℂ) + 1 + 1 - 1) / 2 = 1 := by norm_num

theorem semion : (1 + I) / (Real.sqrt 2 : ℂ) = Complex.exp (↑(Real.pi / 4) * I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by
    have : (0:ℝ) < Real.sqrt 2 := by positivity
    exact_mod_cast this.ne'
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  field_simp
  push_cast
  linear_combination (1 + I) * h2 / 2

theorem ising (z : ℂ) : (1 + 2 * z - 1) / 2 = z := by ring

theorem casimir_coefficient : (1.047:ℝ) < Real.pi * 2 * 1 / 6 ∧ Real.pi * 2 * 1 / 6 < 1.048 := by
  have h1 := Real.pi_gt_d4; have h2 := Real.pi_lt_d4
  constructor <;> linarith

end WikiPhysics.CentralCharge
