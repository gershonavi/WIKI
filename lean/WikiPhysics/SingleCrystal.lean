import WikiPhysics.Basic

/-!
# Single crystal (גביש יחיד)

Checks of the worked numbers of the article.

* **X-ray density of silicon**: `ρ = 8 M / (N_A a³)` for the diamond structure (8 atoms per cubic
  cell), with `a = 5.431020511 × 10⁻¹⁰ m`, `M = 28.0855 g/mol` and the exact SI value of `N_A`,
  lies between 2328.9 and 2329.1 kg/m³.
* **Bragg reflection Si(111)**: `d₁₁₁ = a/√3` lies between 3.1355 and 3.1357 Å, and with
  `λ = 1.5406 Å` the value `sin θ = λ / (2 d)` lies between 0.2456 and 0.2457.
* **Anisotropic Young's modulus of copper**: with `s₁₁ = 15.0`, `s₁₂ = −6.3`, `s₄₄ = 13.3`
  (units 10⁻¹² Pa⁻¹) the [111] compliance is `15.0 − 2·14.65/3 ≈ 5.23`, so `E₁₁₁ / E₁₀₀ ≈ 2.87`.
* **Scheil equation**: the mass-balance step `(1−f) dC − C df = −k C df` is equivalent to
  `(1−f) dC = (1−k) C df` (pure algebra); the zone-melting profile at `x = 0` equals `k C₀`.
  The closed form `(1−f)^{k−1}` and its numerical values (1.569, 4.47) involve real powers and are
  **not** checked.
* **Czochralski heat balance**: `v = k_s G / (ρ L) = 22·3000/(2330·1.8·10⁶)` lies between
  1.5·10⁻⁵ and 1.6·10⁻⁵ m/s; the 300 mm, 2 m ingot mass `π·0.15²·2·2330` lies between 329 and 330 kg.
* **IACS**: `100·1.7241/1.52 ≈ 113.4`, `100·1.7241/1.67 ≈ 103.2`, `100·1.7241/1.49 ≈ 115.7`
  (not 115.4, the value printed in the English source table).
* **Diffusional creep**: grain growth by a factor 100 reduces `d⁻²` by `10⁴` and `d⁻³` by `10⁶`.
* **Kerf loss**: `1000/0.925 > 1080` wafers per metre and `0.15/0.925 ≈ 16 %` lost.

**Experimental axiom**: the macroscopic density of a natural-silicon single crystal at room
temperature, `2329 ± 1 kg/m³`. The central value is the commonly quoted measured value; the
±1 kg/m³ bar is **ours** and is much wider than the uncertainty of modern measurements (which
reach parts in 10⁸ for the Avogadro-project spheres). The theorem `density_within_error_bar` proves
that the X-ray density computed from the lattice parameter falls inside the bar. The lattice
parameter and molar mass are typed in as values from the literature (from memory), not as axioms.
Not checked: the vacancy-concentration formula (Stirling's approximation and the exponential),
real powers in the Scheil profile, and Hall–Petch.
-/

namespace WikiPhysics.SingleCrystal

open Real

noncomputable section

/-! ## X-ray density of silicon -/

/-- lattice parameter of silicon (m) -/
def aSi : ℝ := 5.431020511e-10
/-- molar mass of natural silicon (kg/mol) -/
def MSi : ℝ := 28.0855e-3

/-- density of the diamond structure: 8 atoms per cubic cell -/
def xrayDensity : ℝ := 8 * MSi / (NA * aSi ^ 3)

theorem xrayDensity_bounds : 2328.9 < xrayDensity ∧ xrayDensity < 2329.1 := by
  have hpos : 0 < NA * aSi ^ 3 := by unfold NA aSi; positivity
  unfold xrayDensity
  constructor
  · rw [lt_div_iff₀ hpos]; unfold NA aSi MSi; norm_num
  · rw [div_lt_iff₀ hpos]; unfold NA aSi MSi; norm_num

/-- measured macroscopic density of a natural-Si single crystal (kg/m³) -/
axiom rhoSi_exp : ℝ
/-- our bar: ±1 kg/m³ around 2329 -/
axiom rhoSi_exp_bar : 2328 ≤ rhoSi_exp ∧ rhoSi_exp ≤ 2330

theorem density_within_error_bar :
    |xrayDensity - rhoSi_exp| ≤ 1.1 := by
  obtain ⟨h1, h2⟩ := xrayDensity_bounds
  obtain ⟨e1, e2⟩ := rhoSi_exp_bar
  rw [abs_le]; constructor <;> linarith

/-! ## Bragg reflection Si(111) -/

theorem sqrt3_bounds : (1.7320 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 1.7321 := by
  constructor
  · rw [show (1.7320 : ℝ) = Real.sqrt (1.7320 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (1.7321 : ℝ) = Real.sqrt (1.7321 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- `d₁₁₁ = a/√3` in ångström -/
theorem d111_bounds : (3.1355 : ℝ) < 5.431020511 / Real.sqrt 3 ∧
    5.431020511 / Real.sqrt 3 < 3.1357 := by
  obtain ⟨h1, h2⟩ := sqrt3_bounds
  have hs : 0 < Real.sqrt 3 := by linarith
  constructor
  · rw [lt_div_iff₀ hs]; nlinarith
  · rw [div_lt_iff₀ hs]; nlinarith

/-- `sin θ = λ/(2d)` for Cu Kα₁, with d between the bounds above -/
theorem bragg_sin (d : ℝ) (h1 : 3.1355 < d) (h2 : d < 3.1357) :
    (0.2456 : ℝ) < 1.5406 / (2 * d) ∧ 1.5406 / (2 * d) < 0.2457 := by
  have hd : 0 < 2 * d := by linarith
  constructor
  · rw [lt_div_iff₀ hd]; nlinarith
  · rw [div_lt_iff₀ hd]; nlinarith

/-! ## Young's modulus of copper -/

def s11 : ℝ := 15.0
def s12 : ℝ := -6.3
def s44 : ℝ := 13.3

/-- inverse Young's modulus in a cubic crystal along a direction with orientation factor `Γ` -/
def invE (Γ : ℝ) : ℝ := s11 - 2 * (s11 - s12 - s44 / 2) * Γ

theorem invE_100 : invE 0 = 15 := by unfold invE s11; norm_num

/-- along [111], `l₁²l₂² + l₂²l₃² + l₃²l₁² = 3 · (1/3)² = 1/3` -/
theorem gamma_111 : 3 * ((1 / 3 : ℝ) * (1 / 3)) = 1 / 3 := by norm_num

theorem invE_111 : invE (1 / 3) = 15 - 2 * 14.65 / 3 := by unfold invE s11 s12 s44; norm_num

theorem invE_111_approx : 5.23 < invE (1 / 3) ∧ invE (1 / 3) < 5.24 := by
  rw [invE_111]; constructor <;> norm_num

/-- `E₁₁₁/E₁₀₀ = s₁₁ / (1/E₁₁₁)` is between 2.86 and 2.87 -/
theorem anisotropy_ratio : 2.86 < 15 / invE (1 / 3) ∧ 15 / invE (1 / 3) < 2.87 := by
  rw [invE_111]; constructor <;> norm_num

/-! ## Scheil equation: the algebraic step -/

theorem scheil_step (f k C dC df : ℝ) :
    ((1 - f) * dC - C * df = -k * C * df) ↔ ((1 - f) * dC = (1 - k) * C * df) := by
  constructor <;> intro h <;> linarith

/-- zone-melting single pass `C₀[1 − (1−k) e^{−kx/l}]` at `x = 0` -/
theorem zone_start (C₀ k l : ℝ) : C₀ * (1 - (1 - k) * Real.exp (-k * 0 / l)) = k * C₀ := by
  rw [mul_zero, zero_div, Real.exp_zero]; ring

/-! ## Czochralski -/

theorem pull_rate : (1.5e-5 : ℝ) < 22 * 3000 / (2330 * 1.8e6) ∧
    22 * 3000 / (2330 * 1.8e6) < (1.6e-5 : ℝ) := by
  constructor <;> norm_num

/-- 1.57·10⁻⁵ m/s is about 0.94 mm per minute -/
theorem pull_rate_mm_per_min : (93 / 100 : ℝ) < (22 * 3000 * 60000) / (2330 * 1800000) ∧
    (22 * 3000 * 60000 : ℝ) / (2330 * 1800000) < 95 / 100 := by
  constructor <;> rw [div_lt_div_iff₀ (by norm_num) (by norm_num)] <;> norm_num

theorem ingot_mass : 329 < Real.pi * 0.15 ^ 2 * 2 * 2330 ∧ Real.pi * 0.15 ^ 2 * 2 * 2330 < 330 := by
  have := Real.pi_gt_d4
  have := Real.pi_lt_d4
  constructor <;> nlinarith

/-! ## IACS -/

def iacs (ρ : ℝ) : ℝ := 100 * 1.7241 / ρ

theorem iacs_SC_Cu : 113.4 < iacs 1.52 ∧ iacs 1.52 < 113.5 := by unfold iacs; constructor <;> norm_num
theorem iacs_poly_Cu : 103.2 < iacs 1.67 ∧ iacs 1.67 < 103.3 := by unfold iacs; constructor <;> norm_num
theorem iacs_SC_Cu_proc : 117.1 < iacs 1.472 ∧ iacs 1.472 < 117.2 := by unfold iacs; constructor <;> norm_num
theorem iacs_AgCu : 127.7 < iacs 1.35 ∧ iacs 1.35 < 127.8 := by unfold iacs; constructor <;> norm_num

/-- single-crystal Ag: 115.7 %, not the 115.4 % printed in the source table -/
theorem iacs_SC_Ag : 115.7 < iacs 1.49 ∧ iacs 1.49 < 115.8 := by unfold iacs; constructor <;> norm_num

/-- grain-boundary and defect contribution in copper wire: 0.15 μΩ·cm, about 9 % -/
theorem gb_fraction : (1.67 - 1.52 : ℝ) = 0.15 ∧ (0.089 : ℝ) < 0.15 / 1.67 ∧ 0.15 / 1.67 < (0.090 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-! ## Diffusional creep -/

theorem nabarro_herring_factor (d : ℝ) (hd : d ≠ 0) : (1 / (100 * d) ^ 2) / (1 / d ^ 2) = 1 / 10 ^ 4 := by
  field_simp; ring

theorem coble_factor (d : ℝ) (hd : d ≠ 0) : (1 / (100 * d) ^ 3) / (1 / d ^ 3) = 1 / 10 ^ 6 := by
  field_simp; ring

/-! ## Kerf loss -/

theorem wafers_per_metre : (1081 : ℝ) < 1000 / 0.925 ∧ 1000 / 0.925 < (1082 : ℝ) := by
  constructor <;> norm_num

theorem kerf_fraction : (0.16 : ℝ) < 0.15 / 0.925 ∧ 0.15 / 0.925 < (0.17 : ℝ) := by
  constructor <;> norm_num

theorem thin_wire_gain : (1.08 : ℝ) < (1000 / 0.855) / (1000 / 0.925) ∧
    (1000 / 0.855) / (1000 / 0.925) < (1.09 : ℝ) := by
  constructor <;> norm_num

end

end WikiPhysics.SingleCrystal
