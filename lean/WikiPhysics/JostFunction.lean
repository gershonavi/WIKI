import WikiPhysics.Basic

/-!
# Jost function (פונקציית יוסט)

**No experimental axiom**: a construction of scattering theory; the checks are of
its algebra.

Checks:
* `square_well_jost`: from the matching conditions at `r = R`,
  `A c + B s = E` and `−A K s + B K c = i k E` (with `c² + s² = 1`), it follows that
  `K A = K E c − i k E s`, i.e. `F(k) = A = e^{ikR}(cos KR − (ik/K) sin KR)`;
* `s_matrix_unitary`: if `F(−k) = conj F(k) ≠ 0`, then `|S|² = |F(−k)/F(k)|² = 1`;
* `bound_state_condition`: `cos x + (κ/K) sin x = 0` with `sin x ≠ 0` is
  `K cos x / sin x = −κ` (i.e. `K cot KR = −κ`);
* `levinson_small_k`: `π − 0.01 · 4.549` lies between 3.0960 and 3.0962, matching
  the numerical `δ(0.01) = 3.0961` for the example (`a = 4.549` taken as input).
-/

namespace WikiPhysics.JostFunction

open WikiPhysics Complex

theorem square_well_jost (A B E K k c s : ℂ)
    (hs : c ^ 2 + s ^ 2 = 1)
    (h1 : A * c + B * s = E) (h2 : -A * K * s + B * K * c = I * k * E) :
    K * A = K * E * c - I * k * E * s := by
  linear_combination (K * c) * h1 - s * h2 + (-A * K) * hs

theorem s_matrix_unitary (z : ℂ) (hz : z ≠ 0) :
    Complex.normSq ((starRingEnd ℂ) z / z) = 1 := by
  rw [map_div₀, Complex.normSq_conj]
  have : Complex.normSq z ≠ 0 := by
    rw [Ne, Complex.normSq_eq_zero]; exact hz
  field_simp

theorem bound_state_condition (K κ x : ℝ) (hK : K ≠ 0) (hs : Real.sin x ≠ 0)
    (h : Real.cos x + κ / K * Real.sin x = 0) : K * Real.cos x / Real.sin x = -κ := by
  rw [div_eq_iff hs]
  have : K * (Real.cos x + κ / K * Real.sin x) = 0 := by rw [h, mul_zero]
  have e : K * (Real.cos x + κ / K * Real.sin x) = K * Real.cos x + κ * Real.sin x := by
    field_simp
  linarith

theorem levinson_small_k : 3.0960 < Real.pi - 0.01 * 4.549 ∧ Real.pi - 0.01 * 4.549 < 3.0962 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor <;> linarith

end WikiPhysics.JostFunction
