import WikiPhysics.Basic

/-!
# Virasoro algebra — אלגברת וירסורו

**No experimental axiom.** This is a mathematical article; the file checks its algebra.

* `witt_bracket`: for `l_n = −z^{n+1} d/dz` acting on `z^k` (`l_n z^k = −k z^{n+k}`), the
  coefficient of `z^{m+n+k}` in `[l_m, l_n] z^k` is `k(n + k) − k(m + k)`, which equals the
  coefficient `−(m − n) k` of `(m − n) l_{m+n} z^k`;
* `cocycle_jacobi`: the central term `ω(m, n) = (m³ − m) δ_{m+n,0}` satisfies the 2-cocycle
  identity `(m − n) ω(m+n, p) + (n − p) ω(n+p, m) + (p − m) ω(p+m, n) = 0` whenever
  `m + n + p = 0` (this is exactly the Jacobi identity for the central part);
* `cocycle_m_cubed`: so does `m³` itself, and `coboundary_shift`: `m³` and `m³ − m` differ by
  the coboundary `(m − (−m)) λ` with `λ = 1/2`, i.e. by `m`;
* `sl2_no_central`: `m³ − m = 0` for `m ∈ {−1, 0, 1}`;
* `bracket_2_minus2`: `[L_2, L_{−2}] = 4L_0 + c/2` (coefficient check: `2 − (−2) = 4`,
  `(8 − 2)/12 = 1/2`);
* `kac_level2`: the level-2 Gram determinant
  `(4h + c/2)·4h(2h + 1) − (6h)² = 2h(16h² + 2h(c − 5) + c)`;
  `ising_nulls`: it vanishes at c = 1/2 for h = 0, 1/16 and 1/2;
  `tricritical_nulls`: at c = 7/10 for h = 1/10 and 7/16;
* `minimal_models`: `1 − 6/(m(m+1))` equals 1/2, 7/10, 4/5 for m = 3, 4, 5;
* `critical_dimension`: the ground-state shift `−(D − 2)/24` with ζ(−1) = −1/12 equals −1
  exactly when D = 26, and `ghost_cancellation`: D − 26 = 0 for D = 26.
-/

namespace WikiPhysics.VirasoroAlgebra

theorem witt_bracket (m n k : ℤ) : k * (n + k) - k * (m + k) = -(m - n) * k := by ring

/-- the cocycle restricted to `m + n = 0`, written as a function of the first index -/
def w (m : ℤ) : ℤ := m ^ 3 - m

theorem cocycle_jacobi (m n : ℤ) :
    (m - n) * w (m + n) + (n - (-m - n)) * w (n + (-m - n)) + ((-m - n) - m) * w ((-m - n) + m) = 0 := by
  unfold w; ring

theorem cocycle_m_cubed (m n : ℤ) :
    (m - n) * (m + n) ^ 3 + (n - (-m - n)) * (n + (-m - n)) ^ 3 + ((-m - n) - m) * ((-m - n) + m) ^ 3 = 0 := by
  ring

theorem coboundary_shift (m : ℚ) : m ^ 3 - (m ^ 3 - m) = (m - (-m)) * (1 / 2) := by ring

theorem sl2_no_central : w (-1) = 0 ∧ w 0 = 0 ∧ w 1 = 0 := by unfold w; norm_num

theorem bracket_2_minus2 : (2 : ℚ) - (-2) = 4 ∧ ((2 : ℚ) ^ 3 - 2) / 12 = 1 / 2 := by norm_num

theorem kac_level2 (h c : ℚ) :
    (4 * h + c / 2) * (4 * h * (2 * h + 1)) - (6 * h) ^ 2 = 2 * h * (16 * h ^ 2 + 2 * h * (c - 5) + c) := by
  ring

def kac2 (h c : ℚ) : ℚ := 2 * h * (16 * h ^ 2 + 2 * h * (c - 5) + c)

theorem ising_nulls : kac2 0 (1 / 2) = 0 ∧ kac2 (1 / 16) (1 / 2) = 0 ∧ kac2 (1 / 2) (1 / 2) = 0 := by
  unfold kac2; norm_num

theorem tricritical_nulls : kac2 (1 / 10) (7 / 10) = 0 ∧ kac2 (7 / 16) (7 / 10) = 0 := by
  unfold kac2; norm_num

theorem minimal_models : (1 : ℚ) - 6 / (3 * 4) = 1 / 2 ∧ (1 : ℚ) - 6 / (4 * 5) = 7 / 10 ∧
    (1 : ℚ) - 6 / (5 * 6) = 4 / 5 := by norm_num

theorem critical_dimension (D : ℚ) : -(D - 2) / 24 = -1 ↔ D = 26 := by
  constructor
  · intro hD; linarith
  · intro hD; rw [hD]; norm_num

theorem ghost_cancellation : (26 : ℚ) - 26 = 0 := by norm_num

end WikiPhysics.VirasoroAlgebra
