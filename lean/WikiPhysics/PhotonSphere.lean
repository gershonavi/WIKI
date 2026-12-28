import WikiPhysics.Basic

/-!
# Photon sphere (ספירת הפוטונים)

**Experimental axiom** (µas): shadow diameter of Sgr A*, `48.7 ± 7.0` (Event Horizon Telescope, 2022; published error).
The prediction uses the independently measured mass and distance (GRAVITY: 4.297 × 10⁶ solar masses, 8277 pc), taken at their
central values.
* `shadow_within_error_bar`: `2√27 GM/(c²D) ≈ 53.2` lies inside;
* `unlensed_excluded`: the photon sphere (`6 GM/c²`) and the horizon (`4 GM/c²`) without light bending lie outside.

Derivations in `G = c = 1`: `potential_derivative`, `critical_radius`, `barrier_height` (`b_c² = 27 M²`), `barrier_is_maximum`
(`V(r) ≤ V(3M)` for every `r > 0`), `hover` (the acceleration at `r = 3M` does not depend on the speed), Kerr values at
`a = 0` and `a = M`.

Not checked: the geodesic equation, the Kerr formula itself and its value at `a = M/2`, the factor `e^π`, and the figure.
* Second experimental axiom: ring diameter of M87*, 42 ± 3 µas (Event Horizon Telescope, 2019; published error, looked up in arXiv:1906.11243). `m87_within_error_bar`: 39.7 µas for 6.5e9 solar masses at 16.8 Mpc. The mass is partly derived from the same image, so this is a consistency check.
* `instability`: 6M·(1/3M) − 1 = 1, so a deviation grows as e^φ; `orbit_circle`: u = 1/(3M) solves −u + 3Mu² = 0. `charged`: r f' = 2f gives r² − 3Mr + 2Q² = 0; `charged_extreme`.
* `escape_six`, `escape_three`, `escape_near`: sin²ψ at 6M, 3M, 2.2M. `kerr_cubic_extreme`, `kerr_cubic_half`: the radii in the table solve r(r−3)² = 4a².
* `hover_ten_suns`, `ringdown`: worked numbers (√27 = 5.196, √3/9 = 0.19245 as decimals).
-/

namespace WikiPhysics.PhotonSphere

open WikiPhysics

noncomputable section

axiom shadow : ℝ
axiom shadow_measured : (pm 48.7 7.0).mem shadow

/-- `GM/(c²D)` in micro-arcseconds: `GM☉/c² = 1476.625 m`, `1 pc = 3.0856776e16 m`, `1 rad = 2.0626481e11 µas` -/
def thetaG : ℝ := 4.297e6 * 1476.625 / (8277 * 3.0856776e16) * 2.0626481e11

lemma thetaG_val : (5.12 : ℝ) < thetaG ∧ thetaG < (5.13 : ℝ) := by unfold thetaG; constructor <;> norm_num

lemma sqrt27 : (5.196 : ℝ) < Real.sqrt 27 ∧ Real.sqrt 27 < (5.197 : ℝ) := by
  constructor
  · exact (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num)

theorem shadow_within_error_bar : (pm 48.7 7.0).mem (2 * Real.sqrt 27 * thetaG) := by
  obtain ⟨a, b⟩ := thetaG_val
  obtain ⟨p, q⟩ := sqrt27
  constructor
  · show (48.7 : ℝ) - 7.0 ≤ 2 * Real.sqrt 27 * thetaG
    nlinarith
  · show 2 * Real.sqrt 27 * thetaG ≤ (48.7 : ℝ) + 7.0
    nlinarith

theorem unlensed_excluded : 6 * thetaG < shadow ∧ 4 * thetaG < shadow := by
  have h : (48.7 : ℝ) - 7.0 ≤ shadow := shadow_measured.1
  obtain ⟨a, b⟩ := thetaG_val
  constructor <;> linarith

/-- the barrier for light divided by `L²` -/
def V (M r : ℝ) : ℝ := 1 / r ^ 2 - 2 * M / r ^ 3

theorem potential_derivative (M r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (V M) (2 / r ^ 4 * (3 * M - r)) r := by
  have h1 : HasDerivAt (fun x : ℝ => 1 / x ^ 2) (-(2 * r) / (r ^ 2) ^ 2) r := by
    have h := (hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr)
    simpa [one_div] using h
  have h2 : HasDerivAt (fun x : ℝ => 2 * M / x ^ 3) (2 * M * (-(3 * r ^ 2) / (r ^ 3) ^ 2)) r := by
    have h := ((hasDerivAt_pow 3 r).inv (pow_ne_zero 3 hr)).const_mul (2 * M)
    simpa [div_eq_mul_inv] using h
  have h3 := h1.sub h2
  have e : -(2 * r) / (r ^ 2) ^ 2 - 2 * M * (-(3 * r ^ 2) / (r ^ 3) ^ 2) = 2 / r ^ 4 * (3 * M - r) := by
    field_simp
    ring
  rw [e] at h3
  exact h3

theorem critical_radius (M r : ℝ) (hr : r ≠ 0) : 2 / r ^ 4 * (3 * M - r) = 0 ↔ r = 3 * M := by
  have h : 2 / r ^ 4 ≠ 0 := div_ne_zero two_ne_zero (pow_ne_zero 4 hr)
  constructor
  · intro h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 h
    · linarith
  · intro h1; rw [h1]; ring

theorem barrier_height (M : ℝ) (hM : M ≠ 0) : V M (3 * M) = 1 / (27 * M ^ 2) := by
  unfold V
  field_simp
  ring

/-- `V(3M) − V(r) = (r − 3M)² (r + 6M)/(27 M² r³) ≥ 0` -/
theorem barrier_is_maximum (M r : ℝ) (hM : 0 < M) (hr : 0 < r) : V M r ≤ V M (3 * M) := by
  have h : V M (3 * M) - V M r = (r - 3 * M) ^ 2 * (r + 6 * M) / (27 * M ^ 2 * r ^ 3) := by
    rw [barrier_height M hM.ne']
    unfold V
    field_simp
    ring
  have h2 : 0 ≤ (r - 3 * M) ^ 2 * (r + 6 * M) / (27 * M ^ 2 * r ^ 3) := by positivity
  linarith

/-- bracket of the acceleration at `r = 3M`, times `γ²`: the speed cancels -/
theorem hover (M v : ℝ) (hM : M ≠ 0) (hv : 1 - v ^ 2 ≠ 0) :
    1 / (1 - v ^ 2) * (M / (3 * M) ^ 2 - v ^ 2 * (1 - 2 * M / (3 * M)) / (3 * M)) = 1 / (9 * M) := by
  have e : M / (3 * M) ^ 2 - v ^ 2 * (1 - 2 * M / (3 * M)) / (3 * M) = (1 - v ^ 2) / (9 * M) := by
    field_simp
    ring
  rw [e]
  field_simp

/-- Kerr, equatorial orbits, in units of `M` -/
def rKerr (s : ℝ) : ℝ := 2 * (1 + Real.cos (2 / 3 * Real.arccos s))

theorem kerr_zero : rKerr 0 = 3 := by
  unfold rKerr
  rw [Real.arccos_zero, show 2 / 3 * (Real.pi / 2) = Real.pi / 3 by ring, Real.cos_pi_div_three]; norm_num

theorem kerr_extreme : rKerr (-1) = 1 ∧ rKerr 1 = 4 := by
  unfold rKerr
  constructor
  · rw [Real.arccos_neg_one, show 2 / 3 * Real.pi = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  · rw [Real.arccos_one, mul_zero, Real.cos_zero]; norm_num

/-- ten solar masses: photon sphere in km -/
theorem ten_suns : (44.2 : ℝ) < 3 * 10 * 1.476625 ∧ 3 * 10 * 1.476625 < (44.4 : ℝ) := by constructor <;> norm_num

axiom ringM87 : ℝ
axiom ringM87_measured : (pm 42 3).mem ringM87

def thetaM87 : ℝ := 6.5e9 * 1476.625 / (16.8e6 * 3.0856776e16) * 2.0626481e11

theorem m87_within_error_bar : (pm 42 3).mem (2 * Real.sqrt 27 * thetaM87) := by
  obtain ⟨a, b⟩ := sqrt27
  have t1 : (3.818 : ℝ) < thetaM87 := by unfold thetaM87; norm_num
  have t2 : thetaM87 < (3.820 : ℝ) := by unfold thetaM87; norm_num
  constructor
  · show (42 : ℝ) - 3 ≤ 2 * Real.sqrt 27 * thetaM87
    nlinarith
  · show 2 * Real.sqrt 27 * thetaM87 ≤ (42 : ℝ) + 3
    nlinarith

theorem orbit_circle (M : ℝ) (hM : M ≠ 0) : -(1 / (3 * M)) + 3 * M * (1 / (3 * M)) ^ 2 = 0 := by
  first | (field_simp; done) | (field_simp; ring) | (field_simp; norm_num)

theorem instability (M : ℝ) (hM : M ≠ 0) : 6 * M * (1 / (3 * M)) - 1 = 1 := by
  first | (field_simp; done) | (field_simp; ring) | (field_simp; norm_num)

theorem charged (M Q r : ℝ) (hr : r ≠ 0) (h : r * (2 * M / r ^ 2 - 2 * Q ^ 2 / r ^ 3) = 2 * (1 - 2 * M / r + Q ^ 2 / r ^ 2)) :
    r ^ 2 - 3 * M * r + 2 * Q ^ 2 = 0 := by
  have e1 : r * (2 * M / r ^ 2 - 2 * Q ^ 2 / r ^ 3) * r ^ 2 = 2 * M * r - 2 * Q ^ 2 := by
    first | (field_simp; done) | (field_simp; ring)
  have e2 : 2 * (1 - 2 * M / r + Q ^ 2 / r ^ 2) * r ^ 2 = 2 * r ^ 2 - 4 * M * r + 2 * Q ^ 2 := by
    first | (field_simp; done) | (field_simp; ring)
  rw [h, e2] at e1
  linarith

theorem charged_extreme (M : ℝ) : (2 * M) ^ 2 - 3 * M * (2 * M) + 2 * M ^ 2 = 0 := by ring

theorem escape_six : (27 / 6 ^ 2 * (1 - 2 / 6) : ℝ) = 1 / 2 := by norm_num
theorem escape_three : (27 / 3 ^ 2 * (1 - 2 / 3) : ℝ) = 1 := by norm_num
theorem escape_near : |(27 / 2.2 ^ 2 * (1 - 2 / 2.2) : ℝ) - 0.507| < 0.001 := by rw [abs_lt]; constructor <;> norm_num

theorem kerr_cubic_extreme : ((1 : ℝ) * (1 - 3) ^ 2 = 4 * 1 ^ 2) ∧ ((4 : ℝ) * (4 - 3) ^ 2 = 4 * 1 ^ 2) := by constructor <;> norm_num
theorem kerr_cubic_half : |(2.3473 * (2.3473 - 3) ^ 2 : ℝ) - 1| < 0.001 ∧ |(3.5321 * (3.5321 - 3) ^ 2 : ℝ) - 1| < 0.001 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

theorem hover_ten_suns : |(0.19245 * 2.998e8 ^ 2 / 14766.25 / 1e12 : ℝ) - 1.17| < 0.01 := by rw [abs_lt]; constructor <;> norm_num
theorem ringdown : |(62 * 4.92549e-3 : ℝ) - 0.305| < 0.001 ∧ |(2 / (2 * 3.14159 * 5.196 * 0.3054) : ℝ) - 0.20| < 0.001 ∧
    |(2 * 5.196 * 0.3054 : ℝ) - 3.17| < 0.01 := by
  refine ⟨?_, ?_, ?_⟩ <;> (rw [abs_lt]; constructor <;> norm_num)

end

end WikiPhysics.PhotonSphere
