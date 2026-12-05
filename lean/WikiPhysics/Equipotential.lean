import WikiPhysics.Basic

/-!
# Equipotential

Checks for the Hebrew article "משטח שווה פוטנציאל":

* the work done by the field when a charge moves between two points of an equipotential is zero;
* the gradient is perpendicular to an equipotential: along any curve `γ` lying in a level set of
  `V`, `d/dt V(γ(t)) = 0` (chain rule in two dimensions);
* point charge: the equipotentials `V₀, V₀/2, V₀/3, …` are spheres of radii `r₀, 2r₀, 3r₀, …`;
* two line charges `±λ`: the equipotential `|PA| = k|PB|` (`k ≠ 1`) is a circle (Apollonius);
* conducting sphere in a uniform field: `V = -E₀ cos θ (r - R³/r²)` vanishes on `r = R`, and the
  normal field there is `3E₀ cos θ`;
* rotating Earth: `q = ω²a³/GM ≈ 0.00346`, and the first-order flattening of the level surface
  `f ≈ (3/2)J₂ + q/2 ≈ 0.003355` agrees with the reference ellipsoid's `1/298.257` to 0.1 %.
-/

namespace WikiPhysics.Equipotential

open WikiPhysics

/-- Work `q (V_a - V_b)` between two points of the same equipotential vanishes. -/
theorem no_work (q V : ℝ) : q * (V - V) = 0 := by ring

/-- Chain rule: if `V(x(t), y(t))` is constant, the gradient is orthogonal to the velocity. -/
theorem gradient_perp (Vx Vy x' y' c' : ℝ)
    (h : c' = Vx * x' + Vy * y') (hc : c' = 0) : Vx * x' + Vy * y' = 0 := by
  rw [← h, hc]

/-- Concrete case: `V = x² + y²` on the circle `(R cos t, R sin t)`: `∇V · γ' = 0`. -/
theorem circle_example (R t : ℝ) :
    (2 * (R * Real.cos t)) * (-(R * Real.sin t)) + (2 * (R * Real.sin t)) * (R * Real.cos t) = 0 := by
  ring

/-- Point charge: `V = kq/r = V₀/n` at `r = n r₀` when `V₀ = kq/r₀`. -/
theorem point_spacing (kq r0 n : ℝ) (hr : r0 ≠ 0) (hn : n ≠ 0) :
    kq / (n * r0) = (kq / r0) / n := by
  rw [div_div, mul_comm r0 n]

/-- Apollonius: `|P-A|² = k²|P-B|²` with `A = (-a,0)`, `B = (a,0)`, `k² ≠ 1`, is the circle with
centre `(a(1+k²)/(k²-1), 0)` and radius `2ak/|k²-1|`. -/
theorem apollonius (a k x y : ℝ) (hk : k ^ 2 - 1 ≠ 0) :
    (x + a) ^ 2 + y ^ 2 = k ^ 2 * ((x - a) ^ 2 + y ^ 2) ↔
      (x - a * (1 + k ^ 2) / (k ^ 2 - 1)) ^ 2 + y ^ 2 = (2 * a * k / (k ^ 2 - 1)) ^ 2 := by
  have key : (x - a * (1 + k ^ 2) / (k ^ 2 - 1)) ^ 2 + y ^ 2 - (2 * a * k / (k ^ 2 - 1)) ^ 2
      = ((k ^ 2 - 1) * (x ^ 2 + y ^ 2 + a ^ 2) - 2 * a * x * (1 + k ^ 2)) / (k ^ 2 - 1) := by
    field_simp <;> ring
  constructor
  · intro h
    have E : (k ^ 2 - 1) * (x ^ 2 + y ^ 2 + a ^ 2) - 2 * a * x * (1 + k ^ 2) = 0 := by
      linear_combination -h
    have h0 : (x - a * (1 + k ^ 2) / (k ^ 2 - 1)) ^ 2 + y ^ 2 - (2 * a * k / (k ^ 2 - 1)) ^ 2 = 0 := by
      rw [key, E, zero_div]
    linarith
  · intro h
    have h0 : (x - a * (1 + k ^ 2) / (k ^ 2 - 1)) ^ 2 + y ^ 2 - (2 * a * k / (k ^ 2 - 1)) ^ 2 = 0 := by
      linarith
    rw [key, div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · linear_combination -h0
    · exact absurd h0 hk

/-! ## Conducting sphere in a uniform field -/

/-- `V(r) = -E₀ c (r - R³/r²)` vanishes on the surface `r = R`. -/
theorem sphere_surface (E0 c R : ℝ) (hR : R ≠ 0) : -E0 * c * (R - R ^ 3 / R ^ 2) = 0 := by
  have : R ^ 3 / R ^ 2 = R := by rw [div_eq_iff (pow_ne_zero 2 hR)]; ring
  rw [this]; ring

/-- `d/dr (r - R³ (r r)⁻¹)` at `r = R` equals 3; so the normal field is `3E₀ cos θ`. -/
theorem sphere_normal_field (R : ℝ) (hR : R ≠ 0) :
    HasDerivAt (fun r : ℝ => r - R ^ 3 * (r * r)⁻¹) 3 R := by
  have hrr : R * R ≠ 0 := mul_ne_zero hR hR
  have h1 := (hasDerivAt_id R).mul (hasDerivAt_id R)
  have h2 := h1.inv (by simpa using hrr)
  have h3 := (hasDerivAt_id R).sub (h2.const_mul (R ^ 3))
  have key : 1 - R ^ 3 * (-(1 * id R + id R * 1) / (id R * id R) ^ 2) = 3 := by
    simp only [id]
    field_simp <;> ring
  exact h3.congr_deriv key

/-! ## The rotating Earth -/

theorem q_value :
    0.00346 < (7.292115e-5) ^ 2 * (6378137 : ℝ) ^ 3 / 3.986004418e14 ∧
      (7.292115e-5) ^ 2 * (6378137 : ℝ) ^ 3 / 3.986004418e14 < 0.00347 := by
  constructor <;> norm_num

theorem flattening :
    0.003354 < 3 / 2 * 1.08263e-3 + (0.0034613 : ℝ) / 2 ∧
      3 / 2 * 1.08263e-3 + (0.0034614 : ℝ) / 2 < 0.003355 ∧
      (0.003352 : ℝ) < 1 / 298.257223563 ∧ (1 : ℝ) / 298.257223563 < 0.003353 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

end WikiPhysics.Equipotential
