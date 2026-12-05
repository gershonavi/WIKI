import WikiPhysics.Basic

/-!
# גל נשבר — limits and scalings

* Miche's limit in shallow water: `H/L = 0.142 tanh(kh) ≈ 0.142 kh`, i.e. `H/h ≈ 0.142 · 2π ≈ 0.89`;
* Green's law from conserved energy flux `H² √h = const`: a 16-fold depth decrease doubles `H`;
* capillary–gravity waves: `c² = g/k + (σ/ρ)k ≥ 2√(gσ/ρ)` (minimum 23 cm/s at λ ≈ 1.7 cm);
* Iribarren number examples: deep-water wavelength `L₀ = gT²/2π` for `T = 10 s`.
-/

namespace WikiPhysics.BreakingWave
open WikiPhysics

/-- Shallow-water form of Miche's criterion: `0.142 · 2π` lies between 0.89 and 0.893. -/
theorem miche_shallow : 0.89 < 0.142 * (2 * Real.pi) ∧ 0.142 * (2 * Real.pi) < 0.893 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor <;> nlinarith

/-- Green's law: with the energy flux `H² √h` conserved, if the depth drops 16-fold
(`h₁ = 16 h₂`), then `H₂ = 2 H₁`. -/
theorem greens_law (H1 H2 h2 : ℝ) (hH1 : 0 ≤ H1) (hH2 : 0 ≤ H2) (hh : 0 < h2)
    (flux : H1 ^ 2 * Real.sqrt (16 * h2) = H2 ^ 2 * Real.sqrt h2) : H2 = 2 * H1 := by
  have s16 : Real.sqrt (16 * h2) = 4 * Real.sqrt h2 := by
    rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [s16] at flux
  have hs : 0 < Real.sqrt h2 := Real.sqrt_pos.mpr hh
  have e : H2 ^ 2 = (2 * H1) ^ 2 := by
    have := mul_right_cancel₀ (ne_of_gt hs) (show H2 ^ 2 * Real.sqrt h2 = (4 * H1 ^ 2) * Real.sqrt h2 by
      linarith)
    linarith
  have h2H : 0 ≤ 2 * H1 := by linarith
  rw [← Real.sqrt_sq hH2, e, Real.sqrt_sq h2H]

/-- Capillary–gravity dispersion: for `a, b, k > 0`, `(a/k + b k)² ≥ 4ab`, so `c² ≥ 2√(ab)` with
`a = g`, `b = σ/ρ`. Equality at `k² = a/b`. -/
theorem capillary_min (a b k : ℝ) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) :
    4 * (a * b) ≤ (a / k + b * k) ^ 2 := by
  have hk' : k ≠ 0 := ne_of_gt hk
  have prod : a / k * (b * k) = a * b := by field_simp <;> ring
  nlinarith [sq_nonneg (a / k - b * k)]

/-- Numbers for water (`σ = 0.0728 N/m`, `ρ = 1000 kg/m³`, `g = 9.81`): `c_min⁴ = 4gσ/ρ`
gives `c_min` between 0.231 and 0.2313 m/s. -/
theorem capillary_numbers :
    (0.231 : ℝ) ^ 4 < 4 * 9.81 * 0.0728 / 1000 ∧ 4 * 9.81 * 0.0728 / 1000 < (0.2313 : ℝ) ^ 4 := by
  constructor <;> norm_num

/-- The wavelength at the minimum, `λ = 2π √(σ/(ρg))`: `(λ/2π)² = σ/(ρg) ≈ 7.42 × 10⁻⁶ m²`,
so `λ/2π ≈ 2.72 mm` and `λ ≈ 1.71 cm`. -/
theorem capillary_lambda : (0.002723 : ℝ) ^ 2 < 0.0728 / (1000 * 9.81) ∧
    0.0728 / (1000 * 9.81) < (0.002725 : ℝ) ^ 2 ∧
    0.0171 < 2 * Real.pi * 0.002723 ∧ 2 * Real.pi * 0.002725 < 0.01713 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  refine ⟨by norm_num, by norm_num, by nlinarith, by nlinarith⟩

/-- Deep-water wavelength for a 10 s swell: `L₀ = gT²/(2π)` between 156.1 and 156.2 m. -/
theorem L0_10s : 156.1 < 9.81 * 10 ^ 2 / (2 * Real.pi) ∧ 9.81 * 10 ^ 2 / (2 * Real.pi) < 156.2 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hpos : 0 < 2 * Real.pi := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

/-- Iribarren number squared, `ξ² = tan²α · L₀/H`, for `H = 1 m`, `L₀ = 156.2 m`:
a 1:50 beach gives `ξ² < 0.25` (ξ < 0.5, spilling); a 1:10 beach gives `0.25 < ξ² < 3.3²`
(plunging). -/
theorem iribarren : (1 / 50 : ℝ) ^ 2 * 156.2 < 0.5 ^ 2 ∧
    (0.5 : ℝ) ^ 2 < (1 / 10) ^ 2 * 156.1 ∧ (1 / 10 : ℝ) ^ 2 * 156.2 < 3.3 ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- Shallow-water wave speed `√(gh)` at 4 m depth: between 6.26 and 6.27 m/s. -/
theorem shallow_speed : (6.26 : ℝ) ^ 2 < 9.81 * 4 ∧ 9.81 * 4 < (6.27 : ℝ) ^ 2 := by
  constructor <;> norm_num

end WikiPhysics.BreakingWave
