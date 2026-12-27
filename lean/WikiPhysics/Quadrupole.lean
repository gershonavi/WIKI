import WikiPhysics.Basic

/-!
# Quadrupole — קוודרופול

* `traceless`: Σ_i (3x_i² − r²) = 0; `line_moments`, `square_moment`: the two worked arrangements;
* `line_exact`: the exact axial potential of (+q, −2q, +q) is 2qa²/(r(r² − a²)); `line_at_five`: 4 % from the quadrupole term;
* `expansion_identity`: 1 − x/2 + 3x²/8 with x = −2ns + s² gives 1 + ns + (3n² − 1)s²/2 up to terms of order s³;
* `lens_pair`: two opposite thin lenses at distance d have 1/F = d/f², in both planes;
* `ellipsoid`: Q₀ = (2/5) Z (c² − a²) from the second moments; `uranium`: the numbers;
* `iss_within_error_bar`: the nodal precession from J₂ lies within 5.0 ± 0.1 degrees per day (**our** bar, value from memory);
* `earth_sun_power`: the quadrupole formula gives 190–200 W; `lhc_focal_length`.

**Not checked:** the derivation of the precession and radiation formulas, the selection rule I ≥ 1, and the binary-pulsar agreement.
-/

namespace WikiPhysics.Quadrupole

open Real

noncomputable section

theorem traceless (x y z : ℝ) :
    (3 * x ^ 2 - (x ^ 2 + y ^ 2 + z ^ 2)) + (3 * y ^ 2 - (x ^ 2 + y ^ 2 + z ^ 2)) + (3 * z ^ 2 - (x ^ 2 + y ^ 2 + z ^ 2)) = 0 := by
  ring

theorem line_moments (q a : ℝ) :
    q * (3 * a ^ 2 - a ^ 2) + -2 * q * 0 + q * (3 * (-a) ^ 2 - (-a) ^ 2) = 4 * q * a ^ 2 ∧
    q * (0 - a ^ 2) + q * (0 - (-a) ^ 2) = -2 * q * a ^ 2 := by constructor <;> ring

theorem square_moment (q a : ℝ) :
    3 * q * (a / 2) * (a / 2) - 3 * q * (-(a / 2)) * (a / 2) + 3 * q * (-(a / 2)) * (-(a / 2)) - 3 * q * (a / 2) * (-(a / 2))
      = 3 * q * a ^ 2 := by ring

theorem line_exact (q a r : ℝ) (h0 : r ≠ 0) (h1 : r - a ≠ 0) (h2 : r + a ≠ 0) :
    q / (r - a) + q / (r + a) - 2 * q / r = 2 * q * a ^ 2 / (r * ((r - a) * (r + a))) := by
  first | (field_simp; ring) | field_simp

theorem line_at_five : (2 / (5 * (5 ^ 2 - 1)) : ℚ) = 1 / 60 ∧ (2 / 5 ^ 3 : ℚ) = 0.016 ∧ (1 - 0.016 / (1 / 60) : ℚ) = 0.04 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem expansion_identity (n s : ℝ) :
    1 - (-2 * n * s + s ^ 2) / 2 + 3 / 8 * (-2 * n * s + s ^ 2) ^ 2
      = 1 + n * s + (3 * n ^ 2 - 1) / 2 * s ^ 2 + s ^ 3 * (-3 / 2 * n + 3 / 8 * s) := by ring

theorem lens_pair (f d : ℝ) (hf : f ≠ 0) :
    1 / f + 1 / (-f) - d / (f * -f) = d / f ^ 2 ∧ 1 / (-f) + 1 / f - d / (-f * f) = d / f ^ 2 := by
  constructor <;> first | (field_simp; ring) | field_simp

theorem ellipsoid (Z a c : ℝ) : Z * (2 * (c ^ 2 / 5) - a ^ 2 / 5 - a ^ 2 / 5) = 2 / 5 * Z * (c ^ 2 - a ^ 2) := by ring

theorem uranium : (29.8 : ℝ) < 5 * 1100 / (2 * 92) ∧ (5 * 1100 / (2 * 92) : ℝ) < 29.9 ∧
    (2.0 : ℝ) < 29.89 / (2 * 7.44) ∧ (29.89 / (2 * 7.44) : ℝ) < 2.02 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Mean motion of the station: n² = GM/a³. -/
def n : ℝ := √(3.986e14 / 6.79e6 ^ 3)

theorem n_bounds : 1.128e-3 < n ∧ n < 1.129e-3 := by
  unfold n
  constructor
  · apply Real.lt_sqrt_of_sq_lt; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Precession in degrees per day (magnitude), with cos 51.6° = 0.6211 as input. -/
def rate : ℝ := 3 / 2 * 1.0826e-3 * (6378 / 6790) ^ 2 * n * 0.6211 * 86400 * (180 / π)

axiom rate_obs : ℝ
axiom rate_bar : 4.9 ≤ rate_obs ∧ rate_obs ≤ 5.1

theorem rate_bounds : 4.95 < rate ∧ rate < 5.0 := by
  have h := n_bounds
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have e : rate = (3 / 2 * 1.0826e-3 * (6378 / 6790) ^ 2 * 0.6211 * 86400 * 180) * n / π := by unfold rate; ring
  have c1 : (13830 : ℝ) < 3 / 2 * 1.0826e-3 * (6378 / 6790) ^ 2 * 0.6211 * 86400 * 180 := by norm_num
  have c2 : 3 / 2 * 1.0826e-3 * (6378 / 6790) ^ 2 * 0.6211 * 86400 * 180 < (13850 : ℝ) := by norm_num
  have pn : 0 < n := by linarith [h.1]
  rw [e]
  constructor
  · rw [lt_div_iff₀ Real.pi_pos]; nlinarith [h.1]
  · rw [div_lt_iff₀ Real.pi_pos]; nlinarith [h.2]

theorem iss_within_error_bar : 4.9 ≤ rate ∧ rate ≤ 5.1 ∧ |rate - rate_obs| < 0.2 := by
  have h := rate_bounds
  have m := rate_bar
  refine ⟨by linarith [h.1], by linarith [h.2], ?_⟩
  rw [abs_lt]; constructor <;> linarith [h.1, h.2, m.1, m.2]

theorem earth_sun_power :
    (190 : ℝ) < 32 / 5 * (6.6743e-11) ^ 4 / 299792458 ^ 5 * (5.972e24 * 1.989e30) ^ 2 * (5.972e24 + 1.989e30) / (1.496e11) ^ 5 ∧
    (32 / 5 * (6.6743e-11) ^ 4 / 299792458 ^ 5 * (5.972e24 * 1.989e30) ^ 2 * (5.972e24 + 1.989e30) / (1.496e11) ^ 5 : ℝ) < 200 := by
  constructor <;> norm_num

theorem lhc_focal_length : (33 : ℝ) < 7000 / (0.2998 * 223 * 3.1) ∧ (7000 / (0.2998 * 223 * 3.1) : ℝ) < 34 := by
  constructor <;> norm_num

end

end WikiPhysics.Quadrupole
