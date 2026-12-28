import Mathlib

/-!
# Poisson's equation — משוואת פואסון

* `ball_inside`: the inside potential φ = ρ(3R² − r²)/(6ε) has r²φ' = −ρr³/(3ε) and (r²φ')' = −ρr²/ε (derivatives proved with `HasDerivAt`).
* `ball_matches`, `ball_centre`: it meets Q/(4πεr) at the surface, and the centre is 3/2 of the surface.
* `slab`: the temperature q x(L − x)/(2k) has second derivative −q/k; `slab_middle`: the maximum is qL²/(8k).
* `neighbours`: for a quadratic polynomial the average of the six neighbours minus the value is exactly (h²/6)·Laplacian.
* `relaxation_error`: on the 3×3 example each sweep halves the distance from 1/18; `relaxation_four`: the value after four sweeps.
* `junction`: V = eNd²/ε for the triangle field. `gold`, `silicon`, `concrete`, `earth`: worked numbers.
* `coulomb_within_error_bar`: the exponent predicted by Poisson's equation in three dimensions is 2, i.e. q = 0; the PUBLISHED value
  (axiom, Williams, Faller, Hill 1971) is q = (2.7 ± 3.1)·10⁻¹⁶.
-/

namespace WikiPhysics.PoissonEquationBasics

noncomputable section

theorem ball_inside_first (ρ ε R r : ℝ) (hε : ε ≠ 0) :
    HasDerivAt (fun x : ℝ => ρ / (6 * ε) * (3 * R ^ 2 - x ^ 2)) (-(ρ * r) / (3 * ε)) r := by
  have h := ((hasDerivAt_const r (3 * R ^ 2)).sub (hasDerivAt_pow 2 r)).const_mul (ρ / (6 * ε))
  refine h.congr_deriv ?_
  push_cast
  first | (field_simp; done) | (field_simp; ring) | (simp; field_simp; ring)

theorem ball_inside (ρ ε r : ℝ) (hε : ε ≠ 0) :
    HasDerivAt (fun x : ℝ => x ^ 2 * (-(ρ * x) / (3 * ε))) (-(ρ * r ^ 2) / ε) r := by
  have h := (hasDerivAt_pow 3 r).const_mul (-ρ / (3 * ε))
  have e : (fun x : ℝ => x ^ 2 * (-(ρ * x) / (3 * ε))) = fun x : ℝ => -ρ / (3 * ε) * x ^ 3 := by
    funext x; ring
  rw [e]
  refine h.congr_deriv ?_
  push_cast
  first | (field_simp; done) | (field_simp; ring) | (simp; field_simp; ring)

theorem ball_matches (ρ ε R : ℝ) (hε : ε ≠ 0) (hR : R ≠ 0) :
    ρ / (6 * ε) * (3 * R ^ 2 - R ^ 2) = (4 / 3 * Real.pi * R ^ 3 * ρ) / (4 * Real.pi * ε * R) := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  first | (field_simp; done) | (field_simp; ring)

theorem ball_centre (ρ ε R : ℝ) : ρ / (6 * ε) * (3 * R ^ 2 - 0 ^ 2) = 3 / 2 * (ρ / (6 * ε) * (3 * R ^ 2 - R ^ 2)) := by ring

theorem slab (q k L x : ℝ) :
    HasDerivAt (fun y : ℝ => q / (2 * k) * (y * (L - y))) (q / (2 * k) * (L - 2 * x)) x ∧
      HasDerivAt (fun y : ℝ => q / (2 * k) * (L - 2 * y)) (-(q / k)) x := by
  constructor
  · have h := ((hasDerivAt_id' x).mul ((hasDerivAt_const x L).sub (hasDerivAt_id' x))).const_mul (q / (2 * k))
    refine h.congr_deriv ?_
    show q / (2 * k) * (1 * (L - x) + x * (0 - 1)) = q / (2 * k) * (L - 2 * x)
    ring
  · have h := ((hasDerivAt_const x L).sub ((hasDerivAt_id' x).const_mul 2)).const_mul (q / (2 * k))
    refine h.congr_deriv ?_
    show q / (2 * k) * (0 - 2 * 1) = -(q / k)
    ring

theorem slab_middle (q k L : ℝ) : q / (2 * k) * (L / 2 * (L - L / 2)) = q * L ^ 2 / (8 * k) := by ring

/-- φ = a x² + b y² + c z² + (p x + s y + t z) + e; its Laplacian is 2(a + b + c) -/
theorem neighbours (a b c p s t e x y z h : ℝ) :
    let φ := fun u v w : ℝ => a * u ^ 2 + b * v ^ 2 + c * w ^ 2 + p * u + s * v + t * w + e
    (φ (x + h) y z + φ (x - h) y z + φ x (y + h) z + φ x (y - h) z + φ x y (z + h) + φ x y (z - h)) / 6 - φ x y z
      = h ^ 2 / 6 * (2 * (a + b + c)) := by
  intro φ
  simp only [φ]
  ring

theorem relaxation_error (u : ℝ) : (2 * u + 1 / 9) / 4 - 1 / 18 = (u - 1 / 18) / 2 := by ring

theorem relaxation_four : (1 : ℝ) / 18 - (1 / 18) / 2 ^ 4 = 5 / 96 := by norm_num

theorem junction (e N d ε : ℝ) : 1 / 2 * (2 * d) * (e * N * d / ε) = e * N * d ^ 2 / ε := by ring

/-- image charge: attraction energy e²/(16πε₀d) = 1.44/(4d) eV·nm at one nanometre -/
theorem image_charge : (1.44 : ℝ) / (4 * 1) = 0.36 := by norm_num

theorem gold : (16.2 : ℝ) < 79 * 1.44 / 7 ∧ (79 : ℝ) * 1.44 / 7 < 16.3 ∧ (24.3 : ℝ) < 3 / 2 * (79 * 1.44 / 7) ∧ (3 : ℝ) / 2 * (79 * 1.44 / 7) < 24.4 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem silicon : (0.212e-6 : ℝ) ^ 2 < 11.7 * 8.854e-12 * 0.7 / (1.602e-19 * 1e22) ∧
    (11.7 : ℝ) * 8.854e-12 * 0.7 / (1.602e-19 * 1e22) < 0.213e-6 ^ 2 := by constructor <;> norm_num

theorem concrete : (88 : ℝ) < 300 * 2 ^ 2 / (8 * 1.7) ∧ (300 : ℝ) * 2 ^ 2 / (8 * 1.7) < 89 := by constructor <;> norm_num

theorem earth : (6.25e7 : ℝ) < 6.674e-11 * 5.972e24 / 6.371e6 ∧ (6.674e-11 : ℝ) * 5.972e24 / 6.371e6 < 6.26e7 ∧
    (13.6e3 : ℝ) ^ 2 < 2 * (3 / 2 * (6.674e-11 * 5.972e24 / 6.371e6)) ∧ (2 : ℝ) * (3 / 2 * (6.674e-11 * 5.972e24 / 6.371e6)) < 13.7e3 ^ 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- measured deviation of Coulomb's exponent from 2 -/
axiom coulombDeviation : ℝ
axiom coulombDeviation_bar : |coulombDeviation - 2.7e-16| ≤ 3.1e-16

def predictedDeviation : ℝ := 0

theorem coulomb_within_error_bar : |predictedDeviation - 2.7e-16| ≤ 3.1e-16 := by
  unfold predictedDeviation; rw [abs_le]; constructor <;> norm_num

theorem coulomb_bound : |coulombDeviation| < 6e-16 := by
  have h := abs_le.mp coulombDeviation_bar
  rw [abs_lt]
  constructor
  · have : (-3.1e-16 : ℝ) + 2.7e-16 > -6e-16 := by norm_num
    linarith [h.1]
  · have : (3.1e-16 : ℝ) + 2.7e-16 < 6e-16 := by norm_num
    linarith [h.2]

end

end WikiPhysics.PoissonEquationBasics
