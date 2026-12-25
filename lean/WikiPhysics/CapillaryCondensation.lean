import WikiPhysics.Basic

/-!
# Capillary condensation (עיבוי נימי)

**No experimental axiom.** The article's numbers (Kelvin radii of water, condensation
pressures of nitrogen at 77 K in a 5 nm pore) are evaluations of the Kelvin equation with
handbook inputs (γ, V_m), not comparisons with one specific measurement with a published
error bar.

Exact checks of the derivations in the article:
* `kelvin_equation`: equating the chemical-potential shift of the liquid under Laplace
  pressure, `V_m Δp`, with that of the vapour, `RT ln(p/p₀)`, and inserting
  `Δp = −γ(1/r₁ + 1/r₂)` gives `ln(p/p₀) = −(γV_m/RT)(1/r₁ + 1/r₂)`;
* `hemispherical` / `cylindrical`: the two meniscus shapes in a cylindrical pore, and
  `cohan_ratio`: the logarithm on adsorption (cylindrical meniscus) is exactly half of the
  one on desorption (hemispherical meniscus) — the origin of the hysteresis loop in Cohan's
  model; `cohan_order`: hence condensation needs a higher pressure than evaporation;
* `larger_pores_later`: larger pores fill at higher relative pressure;
* numbers: `γV_m/RT` for N₂ at 77.35 K lies in (0.477, 0.478) nm and for water at
  25 °C in (0.5245, 0.5248) nm, with `R = k_B N_A` exact; the 5 nm example
  `−2·0.4775/5 = −0.191`.
-/

namespace WikiPhysics.CapillaryCondensation

open WikiPhysics

/-- Kelvin equation from equal chemical potentials. -/
theorem kelvin_equation (Vm γ r1 r2 RT L : ℝ) (hRT : RT ≠ 0)
    (hmu : Vm * (-(γ * (1 / r1 + 1 / r2))) = RT * L) :
    L = -(γ * Vm / RT) * (1 / r1 + 1 / r2) := by
  field_simp
  linarith

/-- Hemispherical meniscus `r₁ = r₂ = r`: `ln(p/p₀) = −2γV_m/(RT r)`. -/
theorem hemispherical (a r : ℝ) (hr : r ≠ 0) : -a * (1 / r + 1 / r) = -2 * a / r := by
  field_simp
  try ring

/-- Cylindrical meniscus `r₁ = r`, `r₂ = ∞`: `ln(p/p₀) = −γV_m/(RT r)`. -/
theorem cylindrical (a r : ℝ) : -a * (1 / r + 0) = -a / r := by ring

/-- Cohan: adsorption logarithm is half of the desorption logarithm. -/
theorem cohan_ratio (a r : ℝ) (ha : a ≠ 0) (hr : r ≠ 0) : (-a / r) / (-2 * a / r) = 1 / 2 := by
  field_simp
  try ring

/-- Adsorption happens at a higher pressure than desorption (`ln` closer to zero). -/
theorem cohan_order (a r : ℝ) (ha : 0 < a) (hr : 0 < r) : -2 * a / r < -a / r := by
  apply div_lt_div_of_pos_right _ hr
  linarith

/-- Larger pores condense at higher relative pressure. -/
theorem larger_pores_later (a r1 r2 : ℝ) (ha : 0 < a) (h1 : 0 < r1) (h12 : r1 < r2) :
    -2 * a / r1 < -2 * a / r2 := by
  have h2 : 0 < r2 := lt_trans h1 h12
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith

/-- Nitrogen at its boiling point 77.35 K: `γ = 8.85 mN/m`, `V_m = 34.7 cm³/mol`. -/
theorem nitrogen_length :
    (0.477e-9:ℝ) < 8.85e-3 * 34.7e-6 / (R * 77.35) ∧ 8.85e-3 * 34.7e-6 / (R * 77.35) < (0.478e-9:ℝ) := by
  simp only [R, kB, NA]
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

/-- Water at 25 °C: `γ = 71.97 mN/m`, `V_m = 18.07 cm³/mol`. -/
theorem water_length :
    (0.5245e-9:ℝ) < 0.07197 * 18.07e-6 / (R * 298.15) ∧ 0.07197 * 18.07e-6 / (R * 298.15) < (0.5248e-9:ℝ) := by
  simp only [R, kB, NA]
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

/-- 5 nm pore, nitrogen: desorption `ln(p/p₀) = −2·0.4775/5 = −0.191`, adsorption `−0.0955`. -/
theorem five_nm : -2 * (0.4775:ℝ) / 5 = -0.191 ∧ -(0.4775:ℝ) / 5 = -0.0955 := by
  constructor <;> norm_num

end WikiPhysics.CapillaryCondensation
