import WikiPhysics.Basic

/-!
# Distance modulus

Checks for the Hebrew article "מודולוס מרחק":

* Pogson's scale: a factor 100 in flux is exactly 5 magnitudes;
* from the inverse-square law `F(d) = F(10)(10/d)²` and `m = -2.5 log₁₀ F`:
  `μ = m - M = 5 log₁₀(d/10 pc)`;
* the inverse: `d = 10^(μ/5 + 1)` parsec;
* `Δμ = 5` multiplies the distance by exactly 10; extinction `A` inflates the naive distance
  by `10^(A/5)`;
* error propagation: `dd/dμ = 0.2 ln 10 · d`, with `0.4604 < 0.2 ln 10 < 0.4606`;
* in megaparsec: `μ = 5 log₁₀(d/Mpc) + 25`;
* the article's worked numbers (SN 1987A, a Sun-like star in Andromeda).
-/

namespace WikiPhysics.DistanceModulus

open WikiPhysics

/-- `log₁₀`, written out. -/
noncomputable def lg (x : ℝ) : ℝ := Real.log x / Real.log 10

/-- Pogson: `2.5 log₁₀ 100 = 5`. -/
theorem pogson : 2.5 * lg 100 = 5 := by
  have h10 : Real.log 10 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have : Real.log 100 = 2 * Real.log 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.log_pow]; norm_num
  unfold lg; rw [this, mul_div_assoc, div_self h10]; norm_num

/-- The distance modulus from the inverse-square law. -/
theorem modulus (F d : ℝ) (hF : 0 < F) (hd : 0 < d) :
    -2.5 * lg (F * (10 / d) ^ 2) - (-2.5 * lg F) = 5 * lg (d / 10) := by
  unfold lg
  rw [Real.log_mul hF.ne' (by positivity), Real.log_pow, Real.log_div (by norm_num) hd.ne',
    Real.log_div hd.ne' (by norm_num)]
  push_cast
  ring

/-- Inverting: `μ = 5 log₁₀ d - 5` gives `d = 10^(μ/5+1)`. -/
theorem distance_from_mu (d μ : ℝ) (hd : 0 < d) (h : μ = 5 * Real.logb 10 d - 5) :
    d = (10 : ℝ) ^ (μ / 5 + 1) := by
  have e : μ / 5 + 1 = Real.logb 10 d := by rw [h]; ring
  rw [e, Real.rpow_logb (by norm_num) (by norm_num) hd]

/-- Five magnitudes of modulus are a factor of ten in distance. -/
theorem five_mag (μ : ℝ) : (10 : ℝ) ^ ((μ + 5) / 5 + 1) = 10 * (10 : ℝ) ^ (μ / 5 + 1) := by
  rw [show (μ + 5) / 5 + 1 = 1 + (μ / 5 + 1) by ring, Real.rpow_add (by norm_num), Real.rpow_one]

/-- Extinction: using the visual modulus `μ₀ + A` instead of the true `μ₀` inflates the
distance by `10^(A/5)`. -/
theorem extinction (μ₀ A : ℝ) :
    (10 : ℝ) ^ ((μ₀ + A) / 5 + 1) = (10 : ℝ) ^ (A / 5) * (10 : ℝ) ^ (μ₀ / 5 + 1) := by
  rw [← Real.rpow_add (by norm_num)]; ring_nf

/-- Error propagation: `d(μ) = exp(ln 10 · (μ/5 + 1))` has derivative `0.2 ln 10 · d`. -/
theorem error_prop (μ : ℝ) :
    HasDerivAt (fun x => Real.exp (Real.log 10 * (x / 5 + 1)))
      (0.2 * Real.log 10 * Real.exp (Real.log 10 * (μ / 5 + 1))) μ := by
  have h1 : HasDerivAt (fun x => Real.log 10 * (x / 5 + 1)) (Real.log 10 * (1 / 5)) μ := by
    have := (((hasDerivAt_id μ).div_const 5).add_const 1).const_mul (Real.log 10)
    simpa using this
  have h2 := h1.exp
  convert h2 using 1
  ring

/-- `ln 10` from `ln 2` and `1000 = 1024 · (1000/1024)`. -/
theorem log10_bounds : (2.3024 : ℝ) < Real.log 10 ∧ Real.log 10 < 2.3027 := by
  have h2a := Real.log_two_gt_d9
  have h2b := Real.log_two_lt_d9
  have hr : (0 : ℝ) < 1000 / 1024 := by norm_num
  have u := Real.log_le_sub_one_of_pos hr
  have l := Real.one_sub_inv_le_log_of_pos hr
  have u' : Real.log (1000 / 1024) ≤ -0.0234375 := by
    have : (1000 : ℝ) / 1024 - 1 = -0.0234375 := by norm_num
    linarith
  have l' : (-0.024 : ℝ) ≤ Real.log (1000 / 1024) := by
    have : (1 : ℝ) - (1000 / 1024)⁻¹ = -0.024 := by norm_num
    linarith
  have h3 : 3 * Real.log 10 = 10 * Real.log 2 + Real.log (1000 / 1024) := by
    calc 3 * Real.log 10 = Real.log ((10 : ℝ) ^ 3) := by rw [Real.log_pow]; norm_num
      _ = Real.log ((2 : ℝ) ^ 10 * (1000 / 1024)) := by norm_num
      _ = 10 * Real.log 2 + Real.log (1000 / 1024) := by
          rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  generalize Real.log (1000 / 1024) = L at h3 u' l'
  generalize Real.log 2 = a at h3 h2a h2b
  constructor <;> linarith

/-- Hence `δd ≈ 0.4605 d δμ` (the article's "0.461"). -/
theorem error_coeff : (0.4604 : ℝ) < 0.2 * Real.log 10 ∧ 0.2 * Real.log 10 < (0.4606 : ℝ) := by
  obtain ⟨a, b⟩ := log10_bounds
  constructor <;> linarith

/-- In megaparsecs: `5 log₁₀(D·10⁶ pc / 10 pc) = 5 log₁₀ D + 25`. -/
theorem mpc_form (D : ℝ) (hD : 0 < D) : 5 * lg (D * 10 ^ 6 / 10) = 5 * lg D + 25 := by
  have h10 : Real.log 10 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have : Real.log (D * 10 ^ 6 / 10) = Real.log D + 5 * Real.log 10 := by
    rw [show D * 10 ^ 6 / 10 = D * 10 ^ 5 by ring, Real.log_mul hD.ne' (by norm_num),
      Real.log_pow]
    norm_num
  unfold lg; rw [this, add_div, mul_div_assoc, div_self h10]; ring

/-- SN 1987A in the LMC: `m = 2.8`, `μ = 18.5` gives `M = -15.7`; a Sun-like star (`M = 5`) in
Andromeda (`μ = 24.4`) has `m = 29.4`. -/
theorem examples : (2.8 : ℝ) - 18.5 = -15.7 ∧ (5 : ℝ) + 24.4 = 29.4 := by
  constructor <;> norm_num

end WikiPhysics.DistanceModulus
