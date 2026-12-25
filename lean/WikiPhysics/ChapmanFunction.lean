import WikiPhysics.Basic

/-!
# Chapman function (פונקציית צ'פמן)

**No experimental axiom.** The article evaluates the Chapman function for an isothermal model
atmosphere (scale height `H = 8 km`, `R = 6371 km`); this is a model calculation. Exact checks:
* vertical column depth of `ρ₀ e^{−z/H}`: `∫_{z}^{b} ρ₀ e^{−s/H} ds = ρ₀H (e^{−z/H} − e^{−b/H})`
  (fundamental theorem of calculus with the antiderivative `−ρ₀H e^{−s/H}`), which tends to
  `ρ₀ H e^{−z/H}` as `b → ∞`;
* flat-Earth slant path: along a ray at zenith angle `χ`, `z = z₀ + s cos χ`, and
  `ds = dz / cos χ`, so the slant column is `sec χ` times the vertical one;
* Chapman production layer `q ∝ exp(1 − y − S e^{−y})` (`S = ch` or `sec χ`): the exponent has
  derivative `−1 + S e^{−y}`, zero at `y = log S`, where its value is `−log S`, so the peak
  rate is `q_max/S` and the peak rises by `H log S`;
* grazing incidence `ch(X, 90°) ≈ √(πX/2)(1 + 3/(8X))` with `X = 6371/8`: between 35.37 and 35.40.
-/

namespace WikiPhysics.ChapmanFunction

open Real

theorem column_depth (ρ0 H z b : ℝ) (hH : 0 < H) :
    ∫ s in z..b, ρ0 * Real.exp (-s / H) = ρ0 * H * (Real.exp (-z / H) - Real.exp (-b / H)) := by
  have hd : ∀ x ∈ Set.uIcc z b, HasDerivAt (fun s => -(ρ0 * H) * Real.exp (-s / H)) (ρ0 * Real.exp (-x / H)) x := by
    intro x _
    have h1 : HasDerivAt (fun s => -s / H) (-1 / H) x := by
      simpa using ((hasDerivAt_id x).neg).div_const H
    have h2 := (h1.exp).const_mul (-(ρ0 * H))
    convert h2 using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · ring
  · apply Continuous.intervalIntegrable
    exact continuous_const.mul (Real.continuous_exp.comp (continuous_neg.div_const H))

theorem flat_earth_secant (dz χ : ℝ) (hc : Real.cos χ ≠ 0) : (dz / Real.cos χ) * Real.cos χ = dz := by
  field_simp

theorem layer_peak_deriv (S y : ℝ) :
    HasDerivAt (fun t => 1 - t - S * Real.exp (-t)) (-1 + S * Real.exp (-y)) y := by
  have h1 : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-y)) y := by
    simpa using (hasDerivAt_neg y).exp
  have h2 := ((hasDerivAt_const y (1:ℝ)).sub (hasDerivAt_id y)).sub (h1.const_mul S)
  convert h2 using 1
  · simp
  · ring

theorem layer_peak (S : ℝ) (hS : 0 < S) :
    -1 + S * Real.exp (-Real.log S) = 0 ∧ 1 - Real.log S - S * Real.exp (-Real.log S) = -Real.log S := by
  have h : S * Real.exp (-Real.log S) = 1 := by
    rw [Real.exp_neg, Real.exp_log hS]; field_simp
  constructor <;> linarith

theorem grazing :
    (35.37:ℝ) < Real.sqrt (π * (6371 / 8) / 2) * (1 + 3 / (8 * (6371 / 8))) ∧
      Real.sqrt (π * (6371 / 8) / 2) * (1 + 3 / (8 * (6371 / 8))) < 35.40 := by
  have p1 := Real.pi_gt_d4; have p2 := Real.pi_lt_d4
  have s1 : (35.36:ℝ) < Real.sqrt (π * (6371 / 8) / 2) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith
  have s2 : Real.sqrt (π * (6371 / 8) / 2) < (35.37:ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; nlinarith
  constructor <;> nlinarith
end WikiPhysics.ChapmanFunction
