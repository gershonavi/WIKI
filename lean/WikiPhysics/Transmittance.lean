import WikiPhysics.Basic

/-!
# Transmittance (העברה באופטיקה)

* The exponential law solves `Φ' = −μΦ`; products of transmittances and sums of optical densities.
* A clean plate: the series of internal reflections, `(1−R)²/(1−R²) = (1−R)/(1+R) = 2n/(n²+1)`.
* Quarter-wave coating, lens stacks, fibre loss, polarisers: the worked numbers.

**No experimental axiom**: refractive indices and losses are rounded handbook values used as inputs.
The coherent average over phases quoted in the article is not formalised.
* `airy`: `(1−R)² + 4R sin²(δ/2) = 1 + R² − 2R cos δ`; `coefficient_of_finesse`; `phase_average`: the sum left by the average over phases.
* `two_thicknesses`: the reflection factor cancels in the ratio of two plates; `quarter_wave_index`: `((1−Y)/(1+Y))²` with `Y = n₁²/n`.
* Numbers: absorbing plate, NADH (ε = 6220 is a handbook value), slant path, sea water (0.013 per metre from Morel et al. 2007), fibres.
* `brewster_plate`: at Brewster's angle R_s = ((n²−1)/(n²+1))²; ten plates.
-/

namespace WikiPhysics.Transmittance

open Real

noncomputable section

theorem decay (P μ x : ℝ) : HasDerivAt (fun s => P * Real.exp (-μ * s)) (-μ * (P * Real.exp (-μ * x))) x := by
  have h1 : HasDerivAt (fun s : ℝ => -μ * s) (-μ) x := by simpa using (hasDerivAt_id x).const_mul (-μ)
  have h := h1.exp.const_mul P
  convert h using 1
  ring
theorem filters_add (a b : ℝ) : Real.exp (-a) * Real.exp (-b) = Real.exp (-(a + b)) := by
  rw [← Real.exp_add]; ring_nf

/-! ## Clean plate -/

def fresnel (n : ℝ) : ℝ := ((n - 1) / (n + 1)) ^ 2
theorem fresnel_glass : fresnel 1.5 = 0.04 := by unfold fresnel; norm_num
/-- sum of all internal reflections -/
theorem plate_series (R : ℝ) (h0 : 0 ≤ R) (h1 : R < 1) :
    ∑' k : ℕ, (1 - R) ^ 2 * (R ^ 2) ^ k = (1 - R) / (1 + R) := by
  have h2 : R ^ 2 < 1 := by nlinarith
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) h2]
  have a : (1 - R ^ 2) ≠ 0 := by linarith
  have b : (1 + R) ≠ 0 := by linarith
  have e : 1 - R ^ 2 = (1 - R) * (1 + R) := by ring
  have c : (1 - R) ≠ 0 := by linarith
  rw [e]
  field_simp
theorem plate_index (n : ℝ) (hn : 0 < n) : (1 - fresnel n) / (1 + fresnel n) = 2 * n / (n ^ 2 + 1) := by
  unfold fresnel
  have h : n + 1 ≠ 0 := by linarith
  have h1 : 1 - ((n - 1) / (n + 1)) ^ 2 = 4 * n / (n + 1) ^ 2 := by field_simp; ring
  have h2 : 1 + ((n - 1) / (n + 1)) ^ 2 = 2 * (n ^ 2 + 1) / (n + 1) ^ 2 := by field_simp; ring
  rw [h1, h2]
  have h3 : n ^ 2 + 1 ≠ 0 := by positivity
  have h4 : (n + 1) ^ 2 ≠ 0 := by positivity
  rw [div_div_div_cancel_right₀ h4, div_eq_div_iff (by positivity) h3]
  ring
theorem window : |(2 * 1.5 : ℝ) / (1.5 ^ 2 + 1) - 0.923| < 0.001 := by rw [abs_lt]; constructor <;> norm_num
theorem diamond : |(2 * 2.42 : ℝ) / (2.42 ^ 2 + 1) - 0.706| < 0.001 := by rw [abs_lt]; constructor <;> norm_num
theorem coherent_minimum : |((1 - 0.04 : ℝ) / (1 + 0.04)) ^ 2 - 0.852| < 0.001 := by
  rw [abs_lt]; constructor <;> norm_num

/-! ## Coatings, stacks, fibres -/

def coated (n n1 : ℝ) : ℝ := ((n - n1 ^ 2) / (n + n1 ^ 2)) ^ 2
theorem perfect_coating (n n1 : ℝ) (h : n1 ^ 2 = n) : coated n n1 = 0 := by unfold coated; rw [h]; simp
theorem mgf2 : |coated 1.52 1.38 - 0.0126| < 0.0001 := by unfold coated; rw [abs_lt]; constructor <;> norm_num
theorem lens_stack : |(0.96 : ℝ) ^ 30 - 0.294| < 0.001 ∧ |(0.998 : ℝ) ^ 30 - 0.942| < 0.001 := by
  constructor <;> rw [abs_lt] <;> constructor <;> norm_num
/-- 17 dB: `T^10 = 10^(−17)` lies between `0.0199^10` and `0.0200^10` -/
theorem fibre : (0.0199 : ℝ) ^ 10 < 1 / 10 ^ 17 ∧ (1 : ℝ) / 10 ^ 17 < 0.0200 ^ 10 := by constructor <;> norm_num
theorem weighted : (0.2 : ℝ) * 0.9 + 0.7 * 0.5 + 0.1 * 0.1 = 0.54 := by norm_num
theorem third_polariser : (1 / 2 : ℝ) * (√2 / 2) ^ 2 * (√2 / 2) ^ 2 = 1 / 8 := by
  have h : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have e : (√2 / 2) ^ 2 = (1 / 2 : ℝ) := by rw [div_pow, h]; norm_num
  rw [e]; norm_num

theorem airy (R d : ℝ) : 1 + R ^ 2 - 2 * R * Real.cos d = (1 - R) ^ 2 + 4 * R * Real.sin (d / 2) ^ 2 := by
  have h : Real.cos d = 1 - 2 * Real.sin (d / 2) ^ 2 := by
    have h1 := Real.cos_sq' (d / 2)
    have h2 := Real.cos_two_mul (d / 2)
    have e : 2 * (d / 2) = d := by ring
    rw [e] at h2
    linarith
  rw [h]; ring
theorem coefficient_of_finesse : |(4 * 0.04 / (1 - 0.04) ^ 2 : ℝ) - 0.1736| < 0.0001 ∧ (4 * 0.95 / (1 - 0.95) ^ 2 : ℝ) = 1520 := by
  constructor
  · rw [abs_lt]; constructor <;> norm_num
  · norm_num
theorem phase_average (R : ℝ) (h0 : 0 ≤ R) (h1 : R < 1) : ∑' k : ℕ, (R ^ 2) ^ k = 1 / (1 - R ^ 2) := by
  have h2 : R ^ 2 < 1 := by nlinarith
  rw [tsum_geometric_of_lt_one (by positivity) h2, one_div]
theorem absorbing_plate : |((1 - 0.04) ^ 2 * 0.5 / (1 - 0.04 ^ 2 * 0.5 ^ 2) : ℝ) - 0.461| < 0.001 := by
  rw [abs_lt]; constructor <;> norm_num
theorem two_thicknesses (S μ a b : ℝ) (hS : S ≠ 0) :
    S * Real.exp (-(μ * b)) / (S * Real.exp (-(μ * a))) = Real.exp (-(μ * (b - a))) := by
  rw [mul_div_mul_left _ _ hS, ← Real.exp_sub]; congr 1; ring
/-- extrapolation to zero thickness: 0.80·(0.80/0.60)^(1/2), squared -/
theorem extrapolation : (0.923 : ℝ) ^ 2 < 0.80 ^ 2 * (0.80 / 0.60) ∧ (0.80 : ℝ) ^ 2 * (0.80 / 0.60) < 0.924 ^ 2 := by
  constructor <;> norm_num
theorem quarter_wave_index (n n1 : ℝ) (hn : 0 < n) :
    ((1 - n1 ^ 2 / n) / (1 + n1 ^ 2 / n)) ^ 2 = coated n n1 := by
  unfold coated
  have h1 : 1 - n1 ^ 2 / n = (n - n1 ^ 2) / n := by field_simp
  have h2 : 1 + n1 ^ 2 / n = (n + n1 ^ 2) / n := by field_simp
  rw [h1, h2, div_div_div_cancel_right₀ hn.ne']
theorem nadh : (6220 * 1e-4 : ℝ) = 0.622 ∧ |(2.302585 * 6220 * 1000 / 6.02214e23 : ℝ) - 2.38e-17| < 1e-19 := by
  constructor
  · norm_num
  · rw [abs_lt]; constructor <;> norm_num
theorem slant : (0.9 : ℝ) ^ 2 = 0.81 ∧ |(0.9 : ℝ) ^ 38 - 0.018| < 0.001 := by
  constructor
  · norm_num
  · rw [abs_lt]; constructor <;> norm_num
/-- one percent of the blue light at 354 m: ln 100 = 4.60517 -/
theorem sea : |(4.60517 / 0.013 : ℝ) - 354| < 1 := by rw [abs_lt]; constructor <;> norm_num

theorem brewster_plate : |(((1.5 ^ 2 - 1) / (1.5 ^ 2 + 1)) ^ 2 : ℝ) - 0.148| < 0.001 ∧
    |((1 - 0.148) / (1 + 0.148) : ℝ) - 0.742| < 0.001 ∧ |(0.742 : ℝ) ^ 10 - 0.05| < 0.001 := by
  refine ⟨?_, ?_, ?_⟩ <;> (rw [abs_lt]; constructor <;> norm_num)

end

end WikiPhysics.Transmittance
