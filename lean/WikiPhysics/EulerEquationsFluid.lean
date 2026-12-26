import WikiPhysics.Basic

/-!
# Euler equations (fluid dynamics) — משוואות אוילר (דינמיקת זורמים)

Exact checks of the derivations in the article:
* normal shock (Rankine–Hugoniot) in units p₁ = ρ₁ = 1, u₁² = γM², u₂ = u₁/r:
  `momentum_jump` (1 + γM² = P + γM²/r) and `energy_jump`
  (γ/(γ−1) + γM²/2 = γ/(γ−1)·P/r + γM²/(2r²)) hold for the textbook ratios
  `r = (γ+1)M²/((γ−1)M²+2)` and `P = 1 + 2γ(M²−1)/(γ+1)`;
  `downstream_mach`: M₂² = M²/(rP) = ((γ−1)M²+2)/(2γM²−(γ−1));
  `density_ratio_bound`: r < (γ+1)/(γ−1) for γ > 1;
  `shock_M2`: for γ = 1.4, M = 2 the ratios are 4.5, 8/3, M₂² = 1/3, T₂/T₁ = 27/16;
* `venturi_example`: continuity + Bernoulli, water, A₁/A₂ = 2, v₁ = 1 m/s gives Δp = 1500 Pa;
* `torricelli_example`: √(2·9.81·5) ∈ (9.90, 9.91) m/s;
* `riemann_invariant_air`: 2/(γ−1) = 5 for γ = 1.4.

**Experimental axiom (our bar).** The speed of sound in dry air at 20 °C, `c_air ∈ [342.5, 344.0]` m/s,
a bar chosen by us around the commonly quoted 343.2 m/s.
`laplace_within_error_bar`: the adiabatic (Laplace) value √(γRT/M) with γ = 1.4, T = 293.15 K,
M = 28.965 g/mol lies inside the bar (it is ≈ 343.2 m/s);
`newton_outside_error_bar`: Newton's isothermal value √(RT/M) ≈ 290 m/s lies below it.
γ = 1.4 and M = 28.965 g/mol are inputs, not derived.
-/

namespace WikiPhysics.EulerEquationsFluid

noncomputable section

/-- density ratio ρ₂/ρ₁ across a normal shock -/
def rho21 (γ M : ℝ) : ℝ := (γ + 1) * M ^ 2 / ((γ - 1) * M ^ 2 + 2)
/-- pressure ratio p₂/p₁ across a normal shock -/
def p21 (γ M : ℝ) : ℝ := 1 + 2 * γ / (γ + 1) * (M ^ 2 - 1)

theorem momentum_jump (γ M : ℝ) (hg : γ + 1 ≠ 0) (hd : (γ - 1) * M ^ 2 + 2 ≠ 0) (hM : M ≠ 0) :
    1 + γ * M ^ 2 = p21 γ M + γ * M ^ 2 / rho21 γ M := by
  unfold p21 rho21
  first | (field_simp; ring) | field_simp

theorem energy_jump (γ M : ℝ) (hg : γ + 1 ≠ 0) (hg1 : γ - 1 ≠ 0)
    (hd : (γ - 1) * M ^ 2 + 2 ≠ 0) (hM : M ≠ 0) :
    γ / (γ - 1) + γ * M ^ 2 / 2 =
      γ / (γ - 1) * (p21 γ M / rho21 γ M) + γ * M ^ 2 / (2 * rho21 γ M ^ 2) := by
  unfold p21 rho21
  first | (field_simp; ring) | field_simp

theorem downstream_mach (γ M : ℝ) (hg : γ + 1 ≠ 0) (hd : (γ - 1) * M ^ 2 + 2 ≠ 0) (hM : M ≠ 0)
    (hn : 2 * γ * M ^ 2 - (γ - 1) ≠ 0) :
    M ^ 2 / (rho21 γ M * p21 γ M) = ((γ - 1) * M ^ 2 + 2) / (2 * γ * M ^ 2 - (γ - 1)) := by
  unfold p21 rho21
  have h1 : 1 + 2 * γ / (γ + 1) * (M ^ 2 - 1) = (2 * γ * M ^ 2 - (γ - 1)) / (γ + 1) := by
    first | (field_simp; ring) | field_simp
  rw [h1]
  first | (field_simp; ring) | field_simp

theorem density_ratio_bound (γ M : ℝ) (hγ : 1 < γ) : rho21 γ M < (γ + 1) / (γ - 1) := by
  unfold rho21
  have hg1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hD : 0 < (γ - 1) * M ^ 2 + 2 := by
    have := mul_nonneg hg1.le (sq_nonneg M)
    linarith
  rw [div_lt_div_iff₀ hD hg1]
  nlinarith

theorem shock_M2 : p21 1.4 2 = 4.5 ∧ rho21 1.4 2 = 8 / 3 ∧
    (((1.4 : ℝ) - 1) * 2 ^ 2 + 2) / (2 * 1.4 * 2 ^ 2 - ((1.4 : ℝ) - 1)) = 1 / 3 ∧
    p21 1.4 2 / rho21 1.4 2 = 27 / 16 := by
  unfold p21 rho21
  norm_num

theorem venturi_example : (1000 : ℝ) / 2 * ((2 * 1) ^ 2 - 1 ^ 2) = 1500 := by norm_num

theorem torricelli_example :
    (9.90 : ℝ) < Real.sqrt (2 * 9.81 * 5) ∧ Real.sqrt (2 * 9.81 * 5) < 9.91 := by
  constructor
  · have h : (9.90 : ℝ) = Real.sqrt (9.90 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [h]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · have h : (9.91 : ℝ) = Real.sqrt (9.91 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [h]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem riemann_invariant_air : 2 / ((1.4 : ℝ) - 1) = 5 := by norm_num

/-- Laplace (adiabatic) speed of sound in dry air at 20 °C. -/
def cLaplace : ℝ := Real.sqrt (1.4 * R * 293.15 / 0.028965)
/-- Newton's isothermal speed of sound. -/
def cNewton : ℝ := Real.sqrt (R * 293.15 / 0.028965)

/-- Measured speed of sound in dry air at 20 °C (m/s). -/
axiom c_air : ℝ
/-- Our bar around 343.2 m/s. -/
axiom c_air_bar : (342.5 : ℝ) ≤ c_air ∧ c_air ≤ 344.0

theorem cLaplace_bounds : (343.0 : ℝ) < cLaplace ∧ cLaplace < 343.4 := by
  unfold cLaplace
  constructor
  · have h : (343.0 : ℝ) = Real.sqrt (343.0 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [h]
    apply Real.sqrt_lt_sqrt (by norm_num)
    unfold R kB NA
    norm_num
  · have h : (343.4 : ℝ) = Real.sqrt (343.4 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [h]
    apply Real.sqrt_lt_sqrt
    · unfold R kB NA
      norm_num
    · unfold R kB NA
      norm_num

theorem laplace_within_error_bar : (pm 343.25 0.75).mem cLaplace := by
  obtain ⟨h1, h2⟩ := cLaplace_bounds
  constructor
  · change (343.25:ℝ) - 0.75 ≤ _; linarith
  · change _ ≤ (343.25:ℝ) + 0.75; linarith

theorem cNewton_lt : cNewton < 291 := by
  unfold cNewton
  have h : (291 : ℝ) = Real.sqrt (291 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
  rw [h]
  apply Real.sqrt_lt_sqrt
  · unfold R kB NA
    norm_num
  · unfold R kB NA
    norm_num

theorem newton_outside_error_bar : cNewton < c_air := by
  have := cNewton_lt
  have := c_air_bar.1
  linarith

end

end WikiPhysics.EulerEquationsFluid
