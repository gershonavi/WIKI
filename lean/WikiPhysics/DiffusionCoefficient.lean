import WikiPhysics.Basic

/-!
# Diffusion coefficient — מקדם דיפוזיה

Checks of the derivations and worked numbers in the article.

* **Experimental axioms (bars are ours).** Tabulated binary diffusion coefficients at 25 °C and
  1 atm (values as given by en.wikipedia, "Mass diffusivity"): O₂ in air 0.210 cm²/s and H₂O in air
  0.260 cm²/s. The bars ±0.010 cm²/s are ours (about 5 %).
* **Within.** The Chapman–Enskog formula D = 1.858·10⁻³ √(T³(1/M₁ + 1/M₂))/(p σ₁₂² Ω) with
  Lennard-Jones parameters (σ_O₂ = 3.467 Å, σ_air = 3.711 Å; combined σ₁₂ = 3.589 Å) and collision
  integral Ω = 0.9300 gives 0.2048 cm²/s for O₂–air, inside the bar. The Lennard-Jones parameters
  are tabulated values quoted from memory and Ω was evaluated outside Lean (Neufeld fit), so they
  are inputs, not derived here.
* **Excluded.** The same formula for H₂O–air (σ₁₂ = 3.176 Å, Ω = 1.3303) gives 0.2139 cm²/s,
  outside the water bar: the spherical non-polar potential fails for the polar water molecule.
* **Arrhenius.** `arrhenius_two_points`: if D(T) = D₀ exp(−E/(RT)) then
  ln(D₂/D₁) = (E/R)(1/T₁ − 1/T₂), the formula used to extract E from two measurements.
* **Pressure and temperature scaling.** `pressure_scaling`: D ∝ 1/p.
* **Stokes–Einstein.** r = k_B T/(6πηD) for CO₂ in water (η = 0.890 mPa·s, D = 1.92·10⁻⁹ m²/s)
  lies between 0.127 and 0.129 nm.
* **Kinetic estimate.** D ≈ v̄ℓ/3 with v̄ = 474.8 m/s, ℓ = 66.8 nm gives 1.057·10⁻⁵ m²/s.
* **Porous medium.** D_e = D ε δ/τ with ε = 0.3, δ = 0.8, τ = 3 is 0.08 D.
* **Al in Cu.** √(2Dt) for D = 1.3·10⁻³⁴ m²/s and one year is below 10⁻¹³ m.
-/

namespace WikiPhysics.DiffusionCoefficient

open Real

lemma sqrt_between {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : a ^ 2 < x) (h2 : x < b ^ 2) :
    a < Real.sqrt x ∧ Real.sqrt x < b := by
  constructor
  · have := Real.sqrt_lt_sqrt (sq_nonneg a) h1
    rwa [Real.sqrt_sq ha] at this
  · have := Real.sqrt_lt_sqrt (by nlinarith [sq_nonneg a]) h2
    rwa [Real.sqrt_sq hb] at this

/-- Chapman–Enskog, cm²/s: T in K, M in g/mol, p in atm, σ in Å. -/
noncomputable def chapmanEnskog (T M1 M2 p σ Ω : ℝ) : ℝ :=
  1.858e-3 * Real.sqrt (T ^ 3 * (1 / M1 + 1 / M2)) / (p * σ ^ 2 * Ω)

axiom D_O2_air : ℝ
axiom D_O2_air_bar : (pm 0.210 0.010).mem D_O2_air
axiom D_H2O_air : ℝ
axiom D_H2O_air_bar : (pm 0.260 0.010).mem D_H2O_air

theorem O2_air_sqrt :
    (1320 : ℝ) < Real.sqrt (298.15 ^ 3 * (1 / 32 + 1 / 28.96)) ∧
      Real.sqrt (298.15 ^ 3 * (1 / 32 + 1 / 28.96)) < 1321 :=
  sqrt_between (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem O2_air_within_error_bar :
    (pm 0.210 0.010).mem (chapmanEnskog 298.15 32 28.96 1 3.589 0.9300) := by
  obtain ⟨h1, h2⟩ := O2_air_sqrt
  unfold chapmanEnskog pm Bar.mem
  set s := Real.sqrt (298.15 ^ 3 * (1 / 32 + 1 / 28.96))
  have hd : (0 : ℝ) < 1 * 3.589 ^ 2 * 0.9300 := by norm_num
  constructor
  · show (0.210 : ℝ) - 0.010 ≤ 1.858e-3 * s / (1 * 3.589 ^ 2 * 0.9300)
    rw [le_div_iff₀ hd]; nlinarith
  · show 1.858e-3 * s / (1 * 3.589 ^ 2 * 0.9300) ≤ (0.210 : ℝ) + 0.010
    rw [div_le_iff₀ hd]; nlinarith

theorem H2O_air_sqrt :
    (1544 : ℝ) < Real.sqrt (298.15 ^ 3 * (1 / 18.02 + 1 / 28.96)) ∧
      Real.sqrt (298.15 ^ 3 * (1 / 18.02 + 1 / 28.96)) < 1545 :=
  sqrt_between (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem H2O_air_outside_error_bar :
    ¬ (pm 0.260 0.010).mem (chapmanEnskog 298.15 18.02 28.96 1 3.176 1.3303) := by
  obtain ⟨_, h2⟩ := H2O_air_sqrt
  unfold chapmanEnskog pm Bar.mem
  set s := Real.sqrt (298.15 ^ 3 * (1 / 18.02 + 1 / 28.96))
  have hd : (0 : ℝ) < 1 * 3.176 ^ 2 * 1.3303 := by norm_num
  rintro ⟨h, _⟩
  have h' : (0.260 : ℝ) - 0.010 ≤ 1.858e-3 * s / (1 * 3.176 ^ 2 * 1.3303) := h
  rw [le_div_iff₀ hd] at h'
  nlinarith

/-- D ∝ 1/p at fixed T. -/
theorem pressure_scaling (T M1 M2 p σ Ω : ℝ) (hp : p ≠ 0) (hσ : σ ≠ 0) (hΩ : Ω ≠ 0) :
    chapmanEnskog T M1 M2 p σ Ω = chapmanEnskog T M1 M2 1 σ Ω / p := by
  unfold chapmanEnskog
  first | (field_simp; ring) | field_simp

/-- Arrhenius: ln(D₂/D₁) = (E/R)(1/T₁ − 1/T₂). -/
theorem arrhenius_two_points (D0 E R T1 T2 : ℝ) (hD : 0 < D0) :
    Real.log ((D0 * Real.exp (-E / (R * T2))) / (D0 * Real.exp (-E / (R * T1)))) =
      E / (R * T1) - E / (R * T2) := by
  have h1 : 0 < D0 * Real.exp (-E / (R * T2)) := mul_pos hD (Real.exp_pos _)
  have h2 : 0 < D0 * Real.exp (-E / (R * T1)) := mul_pos hD (Real.exp_pos _)
  rw [Real.log_div h1.ne' h2.ne', Real.log_mul hD.ne' (Real.exp_pos _).ne',
    Real.log_mul hD.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
  ring

/-- Stokes–Einstein radius for CO₂ in water at 25 °C, in metres. -/
theorem stokes_einstein_radius :
    (1.27e-10 : ℝ) < kB * 298.15 / (6 * Real.pi * 0.890e-3 * 1.92e-9) ∧
      kB * 298.15 / (6 * Real.pi * 0.890e-3 * 1.92e-9) < (1.29e-10 : ℝ) := by
  have hl := Real.pi_gt_d4
  have hu := Real.pi_lt_d4
  have hp : 0 < 6 * Real.pi * 0.890e-3 * 1.92e-9 := by positivity
  unfold kB
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem kinetic_estimate_bounds :
    (1.057e-5 : ℝ) < 474.8 * 66.8e-9 / 3 ∧ (474.8 : ℝ) * 66.8e-9 / 3 < 1.058e-5 := by
  constructor <;> norm_num

theorem porous_example (D : ℝ) : D * 0.3 * 0.8 / 3 = 0.08 * D := by ring

theorem al_in_cu : 2 * 1.3e-34 * 3.15576e7 < ((1e-13 : ℝ)) ^ 2 := by norm_num

end WikiPhysics.DiffusionCoefficient
