import WikiPhysics.Basic

/-!
# Particle horizon (אופק החלקיקים)

Exact statements:
* `three_steps`: the toy universe with `a = 1/4, 1/2, 1`;
* `friedmann_factor`: `(a²)² (Ωm/a³ + Ωr/a⁴) = Ωm a + Ωr`;
* `horizon_antiderivative`: `2 (√(a+q) - √q)` has derivative `1/√(a+q)`, so it is the comoving horizon for matter
  plus radiation (in units of `c/(H₀√Ωm)`);
* `horizon_growth`: `d(aχ)/dt = H (aχ) + c` when `χ' = c/a`.

Experiment (axioms; Planck 2018 VI, table 2, TT,TE,EE+lowE+lensing, published 68 % bars; model-dependent fits):
* `H0` 67.36 ± 0.54 km/s/Mpc, `age` 13.797 ± 0.023 Gyr, `r_star` 144.43 ± 0.26 Mpc, `theta_star` 0.0104110 ± 0.0000031.
* `matter_only_outside_error_bar`: `2/(3H₀)` is excluded by the age, for every `H₀` in its bar.
* `horizon_at_recombination`: 279 to 281 Mpc for the central parameters (Ωm = 0.3153, 1+z_eq = 3403, 1+z* = 1090.92).
* `horizon_angle`: seen from the distance `r_star/theta_star` its radius subtends less than 1.2 degrees.

Not checked here: the numerical integral giving 46.1 billion light-years today, the event horizon, inflation.
* `eventual_volume`: (62.8/46.1)³ = 2.53. `angular_distance`: χ/(1+z) at z = 1 and 3. `slow_roll_integral`: 1/(a²H) has antiderivative −1/(aH). `inflation_factor`: 4.26e27/√3403 = 7.3e25 through squares; the logarithm is numerical. The integrals 16.7, 11.1, 21.2 are inputs.
-/

namespace WikiPhysics.ParticleHorizon

noncomputable section

open Real

theorem three_steps : (1 / (1 / 4) + 1 / (1 / 2) + 1 / 1 : ℝ) = 7 := by norm_num

theorem friedmann_factor (a m r : ℝ) (ha : a ≠ 0) : (a ^ 2) ^ 2 * (m / a ^ 3 + r / a ^ 4) = m * a + r := by
  field_simp

theorem horizon_antiderivative (a q : ℝ) (h : 0 < a + q) :
    HasDerivAt (fun a => 2 * (√(a + q) - √q)) (1 / √(a + q)) a := by
  have h0 : HasDerivAt (fun a : ℝ => a + q) 1 a := (hasDerivAt_id a).add_const q
  have h1 := ((h0.sqrt h.ne').sub_const (√q)).const_mul 2
  convert h1 using 1
  have : √(a + q) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  field_simp

theorem horizon_growth (a χ : ℝ → ℝ) (a' c t : ℝ) (ha : a t ≠ 0) (h1 : HasDerivAt a a' t)
    (h2 : HasDerivAt χ (c / a t) t) :
    HasDerivAt (fun t => a t * χ t) (a' / a t * (a t * χ t) + c) t := by
  convert h1.mul h2 using 1
  field_simp

/-! ## Planck 2018 -/

axiom H0 : ℝ
axiom H0_bar : (66.82 : ℝ) ≤ H0 ∧ H0 ≤ (67.90 : ℝ)

/-- billion years -/
axiom age : ℝ
axiom age_bar : (13.774 : ℝ) ≤ age ∧ age ≤ (13.820 : ℝ)

/-- Mpc -/
axiom r_star : ℝ
axiom r_star_bar : (144.17 : ℝ) ≤ r_star ∧ r_star ≤ (144.69 : ℝ)

axiom theta_star : ℝ
axiom theta_star_bar : (0.0104079 : ℝ) ≤ theta_star ∧ theta_star ≤ (0.0104141 : ℝ)

/-- `1/H₀ = 977.8/H₀` billion years -/
theorem matter_only_outside_error_bar : 2 / 3 * (977.8 / H0) < age := by
  have h1 := H0_bar.1
  have h2 := age_bar.1
  have hp : (0 : ℝ) < H0 := by linarith
  have : 977.8 / H0 < (15 : ℝ) := by
    rw [div_lt_iff₀ hp]; linarith
  linarith

/-- comoving horizon at recombination, Mpc -/
def chi_star : ℝ := 299792.458 / 67.36 * (2 * (√(1 / 1090.92 + 1 / 3403) - √(1 / 3403)) / √0.3153)

theorem horizon_at_recombination : (279 : ℝ) < chi_star ∧ chi_star < (281 : ℝ) := by
  have a1 : (0.03479 : ℝ) < √(1 / 1090.92 + 1 / 3403) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have a2 : √(1 / 1090.92 + 1 / 3403) < (0.0348 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have b1 : (0.01714 : ℝ) < √(1 / 3403) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have b2 : √(1 / 3403) < (0.01715 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have c1 : (0.5615 : ℝ) < √0.3153 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have c2 : √0.3153 < (0.5616 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs : (0 : ℝ) < √0.3153 := by linarith [show (0 : ℝ) < 0.5615 by norm_num]
  have k1 : (4450.5 : ℝ) < 299792.458 / 67.36 := by norm_num
  have k2 : (299792.458 / 67.36 : ℝ) < 4450.7 := by norm_num
  have d1 : (0.0628 : ℝ) < 2 * (√(1 / 1090.92 + 1 / 3403) - √(1 / 3403)) / √0.3153 := by
    rw [lt_div_iff₀ hs]
    have : (0.0628 : ℝ) * √0.3153 < 0.0628 * 0.5616 := by linarith
    have n : (0.0628 : ℝ) * 0.5616 < 2 * (0.03479 - 0.01715) := by norm_num
    linarith
  have d2 : 2 * (√(1 / 1090.92 + 1 / 3403) - √(1 / 3403)) / √0.3153 < (0.063 : ℝ) := by
    rw [div_lt_iff₀ hs]
    have : (0.063 : ℝ) * 0.5615 < 0.063 * √0.3153 := by linarith
    have n : 2 * (0.0348 - 0.01714) < (0.063 : ℝ) * 0.5615 := by norm_num
    linarith
  unfold chi_star
  constructor
  · have := mul_lt_mul'' k1 d1 (by norm_num) (by norm_num)
    have n : (279 : ℝ) < 4450.5 * 0.0628 := by norm_num
    linarith
  · have := mul_lt_mul'' k2 d2 (by norm_num) (by linarith [show (0 : ℝ) < 0.0628 by norm_num])
    have n : (4450.7 : ℝ) * 0.063 < 281 := by norm_num
    linarith

/-- angular radius in degrees -/
theorem horizon_angle : chi_star / (r_star / theta_star) * (180 / π) < (1.2 : ℝ) := by
  obtain ⟨_, x2⟩ := horizon_at_recombination
  obtain ⟨r1, _⟩ := r_star_bar
  obtain ⟨t1, t2⟩ := theta_star_bar
  have p1 := Real.pi_gt_d4
  have hr : (0 : ℝ) < r_star := by linarith
  have ht : (0 : ℝ) < theta_star := by linarith [show (0 : ℝ) < 0.0104079 by norm_num]
  have hD : (13840 : ℝ) < r_star / theta_star := by
    rw [lt_div_iff₀ ht]
    have : (13840 : ℝ) * theta_star ≤ 13840 * 0.0104141 := by linarith
    have n : (13840 : ℝ) * 0.0104141 < 144.17 := by norm_num
    linarith
  have hD0 : (0 : ℝ) < r_star / theta_star := by linarith
  have e : chi_star / (r_star / theta_star) < (0.0204 : ℝ) := by
    rw [div_lt_iff₀ hD0]
    have n : (281 : ℝ) < 0.0204 * 13840 := by norm_num
    linarith
  have f : 180 / π < (57.4 : ℝ) := by
    rw [div_lt_iff₀ Real.pi_pos]
    linarith
  have f0 : (0 : ℝ) < 180 / π := by positivity
  calc chi_star / (r_star / theta_star) * (180 / π) < 0.0204 * (180 / π) := by
        exact mul_lt_mul_of_pos_right e f0
    _ < 0.0204 * 57.4 := by linarith
    _ < 1.2 := by norm_num

/-- recession speed of the horizon today, in units of c -/
theorem recession : (4.1 : ℝ) < 46.1 / 14.5 + 1 ∧ (46.1 / 14.5 + 1 : ℝ) < (4.2 : ℝ) := by norm_num

theorem eventual_volume : |((62.8 / 46.1) ^ 3 : ℝ) - 2.53| < 0.01 := by rw [abs_lt]; constructor <;> norm_num

theorem angular_distance : (21.2 / 4 : ℝ) < 11.1 / 2 ∧ |(11.1 / 2 : ℝ) - 5.55| < 0.01 ∧ |(21.2 / 4 : ℝ) - 5.3| < 0.01 := by
  refine ⟨by norm_num, ?_, ?_⟩ <;> (rw [abs_lt]; constructor <;> norm_num)

theorem slow_roll_integral (a H' : ℝ) (ha : a ≠ 0) : HasDerivAt (fun s => -(1 / H') * s⁻¹) (1 / H' * (a ^ 2)⁻¹) a := by
  have h := (hasDerivAt_inv ha).const_mul (-(1 / H'))
  convert h using 1
  ring

theorem inflation_factor : (7.2e25 : ℝ) ^ 2 < (4.26e27) ^ 2 / 3403 ∧ (4.26e27 : ℝ) ^ 2 / 3403 < (7.4e25) ^ 2 := by constructor <;> norm_num

end

end WikiPhysics.ParticleHorizon
