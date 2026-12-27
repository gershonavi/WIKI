import WikiPhysics.Basic

/-!
# Friedmann equations — משוואות פרידמן

* `newtonian_energy`: the energy of a galaxy on a sphere, divided by m x² a²/2, is H² − (8πG/3)ρ.
* `acceleration`: differentiating the first equation and using the fluid equation gives the second (algebraic step with the
  derivatives as variables).
* `power_law`: ρ = ρ₀ a^(−3) solves dρ/da = −3ρ/a, and ρ₀ a^(−4) solves dρ/da = −4ρ/a.
* `turnaround`: Ω/a − (Ω − 1) = 0 at a = Ω/(Ω − 1).
* `critical_density`, `hubble_time`, `acceleration_onset`, `equality`: worked numbers.
* `age_bounds`: (2/(3√0.689))·arsinh√(0.689/0.311)·14.443 lies between 13.75 and 13.82 (billion years), with arsinh u = log(u + √(1+u²)).

**Experimental axiom**: the age of the globular cluster M92, 13.80 ± 0.75 billion years (Ying et al. 2023, published bar, entered from
memory). `lcdm_age_within_error_bar`: the age of the model is in the bar, so the cluster is not demonstrably older than the universe;
`matter_only_excluded`: the age 9.63 of a flat matter-only universe is below the bar. H₀ = 67.7 and Ω = 0.311, 0.689 are inputs (Planck).

**Not checked:** the derivation from general relativity, the numerical distance 1945 Mpc, the flatness estimate.
-/

namespace WikiPhysics.FriedmannEquations

noncomputable section

open Real

theorem newtonian_energy (a ad x G rho k : ℝ) (ha : a ≠ 0) (hx : x ≠ 0)
    (h : (ad * x) ^ 2 / 2 - G * (4 / 3 * π * (a * x) ^ 3 * rho) / (a * x) = -(k * x ^ 2 / 2)) :
    (ad / a) ^ 2 = 8 * π * G / 3 * rho - k / a ^ 2 := by
  have e1 : G * (4 / 3 * π * (a * x) ^ 3 * rho) / (a * x) = 4 / 3 * π * G * rho * a ^ 2 * x ^ 2 := by
    rw [div_eq_iff (mul_ne_zero ha hx)]; ring
  rw [e1] at h
  have h2 : x ^ 2 * (ad ^ 2 - (8 * π * G / 3 * rho * a ^ 2 - k)) = 0 := by linear_combination 2 * h
  have h3 : ad ^ 2 = 8 * π * G / 3 * rho * a ^ 2 - k := by
    rcases mul_eq_zero.mp h2 with h4 | h4
    · exact absurd h4 (pow_ne_zero 2 hx)
    · linarith
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  rw [div_pow, div_eq_iff ha2, sub_mul, div_mul_cancel₀ _ ha2]
  exact h3

/-- `K` = 8πG/3, `L` = Λc²/3, `P` = p/c²; `add`, `rd` are the second derivative of a and the derivative of ρ -/
theorem acceleration (a ad add rho rd P K L : ℝ) (ha : a ≠ 0) (had : ad ≠ 0)
    (diff1 : 2 * ad * add = K * (rd * a ^ 2 + 2 * rho * a * ad) + 2 * L * a * ad)
    (fluid : rd * a = -3 * ad * (rho + P)) : add / a = -(K / 2) * (rho + 3 * P) + L := by
  have h1 : 2 * ad * (add - (-(K / 2) * (rho + 3 * P) + L) * a) = 0 := by
    linear_combination diff1 + K * a * fluid
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact absurd h2 (mul_ne_zero two_ne_zero had)
  · rw [div_eq_iff ha]; linarith

theorem dilution_matter (r0 a : ℝ) (ha : a ≠ 0) :
    HasDerivAt (fun s : ℝ => r0 / s ^ 3) (-3 * (r0 / a ^ 3) / a) a := by
  have h := (hasDerivAt_const a r0).div (hasDerivAt_pow 3 a) (pow_ne_zero 3 ha)
  convert h using 1
  push_cast
  first | (field_simp; done) | (field_simp; ring)

theorem dilution_radiation (r0 a : ℝ) (ha : a ≠ 0) :
    HasDerivAt (fun s : ℝ => r0 / s ^ 4) (-4 * (r0 / a ^ 4) / a) a := by
  have h := (hasDerivAt_const a r0).div (hasDerivAt_pow 4 a) (pow_ne_zero 4 ha)
  convert h using 1
  push_cast
  first | (field_simp; done) | (field_simp; ring)

theorem turnaround (O : ℝ) (h : O - 1 ≠ 0) (h0 : O ≠ 0) : O / (O / (O - 1)) - (O - 1) = 0 := by
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ h0, sub_self]

theorem hubble_time : |3.0857e19 / 67.7 / 3.15576e16 - (14.443 : ℝ)| < 0.001 := by
  rw [abs_lt]; constructor <;> norm_num

theorem critical_density : 8.60 < 3 * (67.7 / 3.0857e19) ^ 2 / (8 * π * 6.6743e-11) * 1e27 ∧
    3 * (67.7 / 3.0857e19) ^ 2 / (8 * π * 6.6743e-11) * 1e27 < 8.62 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp : 0 < 8 * π * 6.6743e-11 := by positivity
  have e : 3 * (67.7 / 3.0857e19) ^ 2 / (8 * π * 6.6743e-11) * 1e27 = 3 * (67.7 / 3.0857e19) ^ 2 * 1e27 / (8 * π * 6.6743e-11) := by ring
  rw [e]
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem acceleration_onset : (0.608 : ℝ) ^ 3 < 0.311 / (2 * 0.689) ∧ 0.311 / (2 * 0.689) < (0.609 : ℝ) ^ 3 := by
  constructor <;> norm_num

theorem equality : |0.311 / 9.1e-5 - (3418 : ℝ)| < 1 := by rw [abs_lt]; constructor <;> norm_num

axiom age_M92 : ℝ
/-- billion years -/
axiom age_M92_bar : (pm 13.80 0.75).mem age_M92

/-- age of the flat universe with matter 0.311 and dark energy 0.689, billion years -/
def ageLCDM : ℝ := 2 * 14.443 / (3 * √0.689) * Real.log (√(0.689 / 0.311) + √(1 + 0.689 / 0.311))

theorem age_bounds : 13.75 < ageLCDM ∧ ageLCDM < 13.82 := by
  have s1 : (0.8300 : ℝ) < √0.689 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : √0.689 < 0.8301 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have u1 : (1.4884 : ℝ) < √(0.689 / 0.311) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have u2 : √(0.689 / 0.311) < 1.4885 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have v1 : (1.7931 : ℝ) < √(1 + 0.689 / 0.311) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have v2 : √(1 + 0.689 / 0.311) < 1.7932 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have l2a := Real.log_two_gt_d9
  have l2b := Real.log_two_lt_d9
  have e1 := Real.exp_one_gt_d9
  have e2 := Real.exp_one_lt_d9
  set y := √(0.689 / 0.311 : ℝ) + √(1 + 0.689 / 0.311 : ℝ) with hy
  have y1 : 3.2815 < y := by linarith
  have y2 : y < 3.2817 := by linarith
  have hy0 : 0 < y := by linarith
  -- log y through bounds on exp 1.1875 and exp 1.1890
  have low : (1.1875 : ℝ) < Real.log y := by
    rw [Real.lt_log_iff_exp_lt hy0]
    have h := Real.exp_bound' (x := 0.1875) (by norm_num) (by norm_num) (n := 5) (by norm_num)
    have h' : Real.exp 0.1875 < 1.2063 := by
      refine lt_of_le_of_lt h ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have : Real.exp 1.1875 = Real.exp 1 * Real.exp 0.1875 := by rw [← Real.exp_add]; norm_num
    rw [this]
    have hp := Real.exp_pos 0.1875
    nlinarith
  have high : Real.log y < 1.1890 := by
    rw [Real.log_lt_iff_lt_exp hy0]
    have h := Real.sum_le_exp_of_nonneg (x := 0.1890) (by norm_num) 5
    have h' : (1.2080 : ℝ) < Real.exp 0.1890 := by
      refine lt_of_lt_of_le ?_ h
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have : Real.exp 1.1890 = Real.exp 1 * Real.exp 0.1890 := by rw [← Real.exp_add]; norm_num
    rw [this]
    nlinarith
  have hd : 0 < 3 * √0.689 := by linarith
  have e : ageLCDM = 2 * 14.443 * Real.log y / (3 * √0.689) := by unfold ageLCDM; rw [← hy]; ring
  rw [e]
  constructor
  · rw [lt_div_iff₀ hd]; nlinarith
  · rw [div_lt_iff₀ hd]; nlinarith

theorem lcdm_age_within_error_bar : (pm 13.80 0.75).mem ageLCDM := by
  obtain ⟨a, b⟩ := age_bounds
  constructor
  · show (13.80 - 0.75 : ℝ) ≤ ageLCDM
    linarith
  · show ageLCDM ≤ (13.80 + 0.75 : ℝ)
    linarith

theorem matter_only_excluded : 2 / 3 * 14.443 < age_M92 := by
  obtain ⟨a, _⟩ := age_M92_bar
  have h : (2 / 3 * 14.443 : ℝ) < 13.80 - 0.75 := by norm_num
  exact lt_of_lt_of_le h a

end

end WikiPhysics.FriedmannEquations
