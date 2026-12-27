import WikiPhysics.Basic

/-!
# Sonoluminescence — סונולומינסנציה

Checks of the derivations and worked numbers in the article.

* `incompressible_flow`: `4πr²·(R²Ṙ/r²) = 4πR²Ṙ` (the same volume flux through every sphere);
* `bernoulli_to_RP`: from `−2Ṙ² − RR̈ + Ṙ²/2 + p_L/ρ = p_∞/ρ` follows `RR̈ + (3/2)Ṙ² = (p_L − p_∞)/ρ`;
* `young_laplace_example`: 2σ/R = 28 800 Pa for σ = 0.072 N/m, R = 5 µm;
* `kinetic_energy`: `2πρR⁴Ṙ²·(1/R) = 2πρR³Ṙ²`, and `rayleigh_energy`: from
  `2πρR³Ṙ² = (4π/3)Δp(R₀³ − R³)` follows `Ṙ² = (2Δp/3ρ)(R₀³/R³ − 1)`;
* `collapse_constant`: 0.747·√(3/2) lies in (0.914, 0.916) (the value of the Beta-function integral, 0.747,
  is quoted, not computed);
* `collapse_time`: 0.915·50 µm·√(1000/101325) lies in (4.53, 4.56) µs; `period`: 1/26.5 kHz ∈ (37.7, 37.8) µs;
* `adiabatic_argon`: 300·10^(3·(5/3 − 1)) = 30 000 K; `adiabatic_diatomic`: the exponent 3·(7/5 − 1) = 6/5 and
  10^(6/5) ∈ (15.8, 15.9), so 300·10^(6/5) ∈ (4730, 4780) K;
* `wien_10000`: 2.898e-3/10⁴ m = 289.8 nm;
* `flash_energy`: 10⁶ photons × 3 eV = 4.8066e-13 J, and over 100 ps a power of 4.8066 mW.

**No experimental axiom.** The article quotes measured temperatures and flash durations only as ranges that
depend on the method and the liquid, not as a value with a published uncertainty, and the adiabatic estimate is
presented as a rough upper bound, not a prediction to be tested.
-/

namespace WikiPhysics.Sonoluminescence

open Real

noncomputable section

theorem incompressible_flow (r R Rd : ℝ) (hr : r ≠ 0) :
    4 * π * r ^ 2 * (R ^ 2 * Rd / r ^ 2) = 4 * π * R ^ 2 * Rd := by
  first | (field_simp; ring) | field_simp

theorem bernoulli_to_RP (R Rd Rdd pL pinf ρ : ℝ) (hρ : ρ ≠ 0)
    (h : -2 * Rd ^ 2 - R * Rdd + Rd ^ 2 / 2 + pL / ρ = pinf / ρ) :
    R * Rdd + 3 / 2 * Rd ^ 2 = (pL - pinf) / ρ := by
  have e : (pL - pinf) / ρ = pL / ρ - pinf / ρ := by ring
  rw [e]; linarith

theorem young_laplace_example : 2 * (0.072 : ℝ) / 5e-6 = 28800 := by norm_num

theorem kinetic_energy (ρ R Rd : ℝ) (hR : R ≠ 0) :
    2 * π * ρ * R ^ 4 * Rd ^ 2 * (1 / R) = 2 * π * ρ * R ^ 3 * Rd ^ 2 := by
  first | (field_simp; ring) | field_simp

theorem rayleigh_energy (ρ R R0 Rd dp : ℝ) (hρ : ρ ≠ 0) (hR : R ≠ 0)
    (h : 2 * π * ρ * R ^ 3 * Rd ^ 2 = 4 / 3 * π * dp * (R0 ^ 3 - R ^ 3)) :
    Rd ^ 2 = 2 * dp / (3 * ρ) * (R0 ^ 3 / R ^ 3 - 1) := by
  have hp := Real.pi_pos.ne'
  have hR3 : R ^ 3 ≠ 0 := pow_ne_zero 3 hR
  have h2 : Rd ^ 2 = (2 * π * ρ * R ^ 3 * Rd ^ 2) / (2 * π * ρ * R ^ 3) := by
    first | (field_simp; ring) | field_simp
  rw [h2, h]
  first | (field_simp; ring) | field_simp

theorem collapse_constant :
    0.914 < (0.747 : ℝ) * Real.sqrt (3 / 2) ∧ (0.747 : ℝ) * Real.sqrt (3 / 2) < 0.916 := by
  have l : (1.2236 : ℝ) < Real.sqrt (3 / 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have u : Real.sqrt (3 / 2) < (1.2248 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> nlinarith

theorem collapse_time :
    4.53e-6 < (0.915 : ℝ) * 50e-6 * Real.sqrt (1000 / 101325) ∧
    (0.915 : ℝ) * 50e-6 * Real.sqrt (1000 / 101325) < 4.56e-6 := by
  have l : (0.0992 : ℝ) < Real.sqrt (1000 / 101325) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have u : Real.sqrt (1000 / 101325) < (0.0994 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> nlinarith

theorem period : 37.7e-6 < (1 : ℝ) / 26.5e3 ∧ (1 : ℝ) / 26.5e3 < 37.8e-6 := by
  constructor <;> norm_num

theorem adiabatic_argon : (300 : ℝ) * 10 ^ 2 = 30000 ∧ (3 : ℝ) * (5 / 3 - 1) = 2 := by
  constructor <;> norm_num

/-- 10^(6/5) via its fifth power: 15.8⁵ < 10⁶ < 15.9⁵. -/
theorem adiabatic_diatomic :
    (3 : ℝ) * (7 / 5 - 1) = 6 / 5 ∧ (15.8 : ℝ) ^ 5 < 10 ^ 6 ∧ (10 : ℝ) ^ 6 < 15.9 ^ 5 ∧
    4730 < (300 : ℝ) * 15.8 ∧ (300 : ℝ) * 15.9 < 4780 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

theorem wien_10000 : (2.898e-3 : ℝ) / 1e4 = 289.8e-9 := by norm_num

theorem flash_energy :
    (1e6 : ℝ) * 3 * 1.602176634e-19 = 4.806529902e-13 ∧
    (4.806529902e-13 : ℝ) / 1e-10 = 4.806529902e-3 := by
  constructor <;> norm_num

end

end WikiPhysics.Sonoluminescence
