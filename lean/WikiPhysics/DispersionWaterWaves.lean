import WikiPhysics.Basic

/-!
# Dispersion of water waves

Checks for the Hebrew article "נפיצה (גלי מים)":

* deep water: if `Ω(k) = √(g k)` then `dΩ/dk = (Ω/k)/2`, i.e. `c_g = c_p/2`;
* the same result from the squared relation `ω² = g k` alone;
* waves in space versus waves in time: `(Λ/λ)/(τ/T) = c_g/c_p`;
* the deep-water criterion: `tanh(kh) > 0.995` once `e^{2kh} > 399`, and `e^6 > 399`;
* shallow water `h < λ/20`: the correction factor `1 - (kh)²/3` exceeds 0.96;
* gravity–capillary waves: `g/k + (σ/ρ) k ≥ 2√(gσ/ρ)` (the minimum phase speed),
  and, with the measured surface tension of water, `c_min ≈ 23 cm/s`;
* Stokes' amplitude dispersion: `1 + ε/2 - ε²/8 ≤ √(1+ε) ≤ 1 + ε/2`;
* numbers: a 10 s swell has `λ ≈ 156 m`; a tsunami over 4 km of ocean moves at ≈ 198 m/s.
-/

namespace WikiPhysics.DispersionWaterWaves

open WikiPhysics

/-- Standard gravity (exact by definition, m/s²). -/
def gn : ℝ := 9.80665

/-- Deep-water group velocity: the derivative of `√(g k)` is half the phase speed. -/
theorem deep_group (g k : ℝ) (hg : 0 < g) (hk : 0 < k) :
    HasDerivAt (fun q => Real.sqrt (g * q)) (Real.sqrt (g * k) / k / 2) k := by
  have h1 : HasDerivAt (fun q => g * q) g k := by
    simpa using (hasDerivAt_id k).const_mul g
  have hne : g * k ≠ 0 := by positivity
  have h2 := h1.sqrt hne
  convert h2 using 1
  have hs : Real.sqrt (g * k) ^ 2 = g * k := Real.sq_sqrt (by positivity)
  have hpos : 0 < Real.sqrt (g * k) := Real.sqrt_pos.mpr (by positivity)
  rw [div_div, div_eq_div_iff (by positivity) (by positivity)]
  nlinarith [hs]

/-- The same, from `ω² = g k`: differentiating gives `2ω ω' = g`, and `g/(2ω) = (ω/k)/2`. -/
theorem deep_group_alg (g k ω : ℝ) (hk : 0 < k) (hω : 0 < ω) (hd : ω ^ 2 = g * k) :
    g / (2 * ω) = ω / k / 2 := by
  rw [div_div, div_eq_div_iff (by positivity) (by positivity)]
  nlinarith [hd]

/-- Waves counted in space over waves counted in time equals `c_g / c_p`. -/
theorem waves_ratio (Λ τ lam T : ℝ) (hΛ : 0 < Λ) (hτ : 0 < τ) (hl : 0 < lam) (hT : 0 < T) :
    (Λ / lam) / (τ / T) = (Λ / τ) / (lam / T) := by
  field_simp

/-- `e^6 > 399`, from `e > 2.7182818283`. -/
theorem exp6_gt : (399 : ℝ) < Real.exp 6 := by
  have h := Real.exp_one_gt_d9
  have h6 : Real.exp 6 = Real.exp 1 ^ 6 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h6]
  have h2 : (2.7182818283 : ℝ) ^ 6 < Real.exp 1 ^ 6 :=
    pow_lt_pow_left₀ h (by norm_num) (by norm_num)
  have h3 : (399 : ℝ) < 2.7182818283 ^ 6 := by norm_num
  linarith

/-- `tanh x = (E-1)/(E+1)` with `E = e^{2x}`; once `E > 399` (`x ≥ 3`, `h ≳ λ/2`) it exceeds 0.995. -/
theorem deep_tanh (E : ℝ) (hE : 399 < E) : (0.995 : ℝ) < (E - 1) / (E + 1) := by
  rw [lt_div_iff₀ (by linarith)]
  linarith

/-- Shallow water `h < λ/20` means `kh < π/10 < 0.315`; then `1 - (kh)²/3 > 0.96`. -/
theorem shallow_factor (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 0.315) : (0.96 : ℝ) < 1 - x ^ 2 / 3 := by
  nlinarith

theorem shallow_pi : Real.pi / 10 < (0.315 : ℝ) := by
  have := Real.pi_lt_d2
  linarith

/-- Minimum phase speed of gravity–capillary waves: `g/k + s k ≥ 2m` where `m² = g s`, `s = σ/ρ`. -/
theorem capillary_min (g s k m : ℝ) (hs : 0 < s) (hk : 0 < k) (hm : m ^ 2 = g * s) :
    2 * m ≤ g / k + s * k := by
  rw [div_add' _ _ _ hk.ne', le_div_iff₀ hk]
  nlinarith [sq_nonneg (m - s * k), hs, hm]

/-- Measured surface tension of water at 20 °C (N/m). -/
axiom σw : ℝ
axiom σw_bar : (pm 0.0728 0.0005).mem σw

/-- `c_min⁴ = 4 g σ/ρ`: with the measured σ, `0.2307 < c_min < 0.2316` m/s. -/
theorem capillary_cmin :
    (0.2307 : ℝ) ^ 4 < 4 * gn * σw / 1000 ∧ 4 * gn * σw / 1000 < (0.2316 : ℝ) ^ 4 := by
  obtain ⟨h1, h2⟩ := σw_bar
  simp only [pm] at h1 h2
  unfold gn
  constructor <;> nlinarith

/-- Stokes: `c_p ∝ √(1+(ka)²)`; upper bound `1 + ε/2`. -/
theorem stokes_upper (ε : ℝ) (hε : 0 ≤ ε) : Real.sqrt (1 + ε) ≤ 1 + ε / 2 := by
  have h : 1 + ε ≤ (1 + ε / 2) ^ 2 := by nlinarith [sq_nonneg ε]
  calc Real.sqrt (1 + ε) ≤ Real.sqrt ((1 + ε / 2) ^ 2) := Real.sqrt_le_sqrt h
    _ = 1 + ε / 2 := Real.sqrt_sq (by linarith)

/-- Stokes: lower bound `1 + ε/2 - ε²/8` (for `0 ≤ ε ≤ 1`), so `c_p = c₀(1 + ε/2) + O(ε²)`. -/
theorem stokes_lower (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    1 + ε / 2 - ε ^ 2 / 8 ≤ Real.sqrt (1 + ε) := by
  have hp : 0 ≤ 1 + ε / 2 - ε ^ 2 / 8 := by nlinarith
  have h : (1 + ε / 2 - ε ^ 2 / 8) ^ 2 ≤ 1 + ε := by
    nlinarith [mul_nonneg (pow_nonneg h0 3) (by linarith : (0 : ℝ) ≤ 8 - ε)]
  calc 1 + ε / 2 - ε ^ 2 / 8 = Real.sqrt ((1 + ε / 2 - ε ^ 2 / 8) ^ 2) := (Real.sqrt_sq hp).symm
    _ ≤ Real.sqrt (1 + ε) := Real.sqrt_le_sqrt h

/-- A 10 s deep-water swell: `λ = g T²/2π ≈ 156 m`. -/
theorem swell_wavelength :
    (156 : ℝ) < gn * 10 ^ 2 / (2 * Real.pi) ∧ gn * 10 ^ 2 / (2 * Real.pi) < (156.1 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  unfold gn
  constructor
  · rw [lt_div_iff₀ (by linarith)]; nlinarith
  · rw [div_lt_iff₀ (by linarith)]; nlinarith

/-- A tsunami over 4000 m of ocean: `√(g h) ≈ 198 m/s` (about 713 km/h). -/
theorem tsunami_speed : (198 : ℝ) ^ 2 < gn * 4000 ∧ gn * 4000 < (199 : ℝ) ^ 2 := by
  unfold gn; constructor <;> norm_num

/-- Interfacial waves: with no upper fluid (`ρ' = 0`) the two-layer relation
`gk(ρ-ρ')/(ρ coth kh + ρ' coth kh')` reduces to `g k tanh(kh) = g k / coth(kh)`. -/
theorem interfacial_reduces (g k ρ C C' : ℝ) (hρ : 0 < ρ) (hC : 0 < C) :
    g * k * (ρ - 0) / (ρ * C + 0 * C') = g * k / C := by
  rw [sub_zero, zero_mul, add_zero]
  field_simp <;> ring

/-- Deep two-layer limit: `coth → 1` gives `Ω² = g k (ρ-ρ')/(ρ+ρ')`. -/
theorem interfacial_deep (g k ρ ρ' : ℝ) (h : 0 < ρ + ρ') :
    g * k * (ρ - ρ') / (ρ * 1 + ρ' * 1) = (ρ - ρ') / (ρ + ρ') * g * k := by
  field_simp

end WikiPhysics.DispersionWaterWaves
