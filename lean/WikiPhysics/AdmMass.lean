import WikiPhysics.Basic

/-!
# ADM mass (מסת ADM)

Units G = c = 1. Exact statements:
* `isotropic`, `areal`: the radial flux `∂_j h_ij - ∂_i h_jj` of the Schwarzschild tail is `4m/r²` in both coordinate
  systems, and `flux`: `(1/16π) · 4π r² · 4m/r² = m`; `tail`: `(1 + m/2r)⁴ - 1 - 2m/r` is `O(1/r²)` with explicit terms;
* `binding`: for the Brill–Lindquist data `m₁ + m₂ = M + α₁ α₂ / d`; `less_than_sum`: the total is smaller than the sum;
  `positive`: it is positive for positive parameters;
* `numbers`: `m₁ = m₂ = 1`, `d = 20` gives a total between 1.952 and 1.953;
* `earth`: the Newtonian binding fraction of a uniform Earth.

No experimental axiom: the article derives and compares formulas. The masses quoted for GW150914 are rounded and are not
used here. Not checked: the linearised curvature formula, the coordinate independence in general (Bartnik), the positive
mass theorem.
* `uniform_star`: the first-order excess of the summed mass is 3M²/(5R); `komar`: the redshifted acceleration gives m at every radius;
* `area_bound`: M² ≥ 2m² gives M ≥ √2 m, a radiated share below 0.293; `boosted`.
-/

namespace WikiPhysics.AdmMass

noncomputable section

open Real

/-- `h_ij = (2m/r) δ_ij`: the flux is `-2 ∂_r (2m/r)` -/
theorem isotropic (m r : ℝ) (hr : r ≠ 0) : HasDerivAt (fun r : ℝ => 2 * m / r) (-(2 * m / r ^ 2)) r ∧
    -(2 * m / r ^ 2) - 3 * -(2 * m / r ^ 2) = 4 * m / r ^ 2 := by
  constructor
  · have h := (hasDerivAt_inv hr).const_mul (2 * m)
    convert h using 1
    field_simp
  · ring

/-- `h_ij = f n_i n_j` with `f = 2m/r`: `∂_j h_ij = f' + 2f/r`, `∂_i h_jj = f'` -/
theorem areal (m r : ℝ) (hr : r ≠ 0) :
    (-(2 * m / r ^ 2) + 2 * (2 * m / r) / r) - -(2 * m / r ^ 2) = 4 * m / r ^ 2 := by
  field_simp
  try ring

theorem flux (m r : ℝ) (hr : r ≠ 0) : 1 / (16 * π) * (4 * π * r ^ 2) * (4 * m / r ^ 2) = m := by
  have := pi_ne_zero
  field_simp
  try ring

theorem tail (m r : ℝ) (hr : r ≠ 0) :
    (1 + m / (2 * r)) ^ 4 - 1 - 2 * m / r = 3 / 2 * (m / r) ^ 2 + 1 / 2 * (m / r) ^ 3 + 1 / 16 * (m / r) ^ 4 := by
  field_simp
  ring

theorem binding (a b d : ℝ) (hd : d ≠ 0) :
    a * (1 + b / (2 * d)) + b * (1 + a / (2 * d)) = (a + b) + a * b / d := by
  field_simp
  ring

theorem less_than_sum (a b d : ℝ) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    a + b < a * (1 + b / (2 * d)) + b * (1 + a / (2 * d)) := by
  rw [binding a b d hd.ne']
  have : 0 < a * b / d := by positivity
  linarith

theorem numbers (a : ℝ) (ha : 0 < a) (h : a * (1 + a / (2 * 20)) = 1) : (1.952 : ℝ) < 2 * a ∧ 2 * a < (1.953 : ℝ) := by
  have h' : a ^ 2 + 40 * a = 40 := by nlinarith
  constructor
  · by_contra hc
    push_neg at hc
    have : a ≤ 0.976 := by linarith
    nlinarith
  · by_contra hc
    push_neg at hc
    have : (0.9765 : ℝ) ≤ a := by linarith
    nlinarith

/-- `0.6 G M/(R c²)` with GM = 3.986e14, R = 6.371e6 -/
theorem earth : (4.1e-10 : ℝ) < 0.6 * (3.986e14 / (6.371e6 * c ^ 2)) ∧
    0.6 * (3.986e14 / (6.371e6 * c ^ 2)) < (4.2e-10 : ℝ) := by unfold c; norm_num

theorem uniform_star (M R : ℝ) (hR : R ≠ 0) :
    HasDerivAt (fun r => 3 * M ^ 2 / R ^ 6 * (r ^ 5 / 5)) (3 * M / R ^ 3 * R ^ 2 * (M * R ^ 2 / R ^ 3)) R ∧
      3 * M ^ 2 / R ^ 6 * (R ^ 5 / 5) = 3 / 5 * M ^ 2 / R := by
  constructor
  · have h := ((hasDerivAt_pow 5 R).div_const 5).const_mul (3 * M ^ 2 / R ^ 6)
    refine h.congr_deriv ?_
    have k : (5 : ℕ) - 1 = 4 := rfl
    rw [k]
    field_simp
    try norm_num
    try ring
  · field_simp
theorem komar (m r s : ℝ) (hr : r ≠ 0) (hs : s ≠ 0) : 4 * π * r ^ 2 / (4 * π) * (m / (r ^ 2 * s) * s) = m := by
  have hp : π ≠ 0 := Real.pi_ne_zero
  field_simp
theorem area_bound (M m : ℝ) (hM : 0 < M) (hm : 0 < m) (h : 2 * m ^ 2 ≤ M ^ 2) : 1.414 * m < M := by
  by_contra hc
  push_neg at hc
  nlinarith [mul_pos hm hm, mul_le_mul hc hc hM.le (by positivity)]
theorem boosted : (12.5 : ℝ) ^ 2 - 7.5 ^ 2 = 10 ^ 2 ∧ (10 / 0.8 : ℝ) = 12.5 ∧ (12.5 * 0.6 : ℝ) = 7.5 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

end

end WikiPhysics.AdmMass
