import WikiPhysics.Basic

/-!
# Outline of acoustics — the speed of sound in water from thermodynamics

* Experimental axiom: speed of sound in pure water at 20 °C, 1482.3 ± 0.1 m/s. The central value is
  Del Grosso & Mader (1972), 1482.34 m/s; the ± 0.1 m/s bar is a conservative window that covers the spread of
  the precision measurements of the 1970s, not a single quoted standard error.
* Theory: Newton–Laplace with the adiabatic correction taken from independent thermodynamic data,
  c² = γ/(ρ κ_T), γ = 1 + T α²/(ρ c_p κ_T), with ρ = 998.21 kg/m³, κ_T = 4.589·10⁻¹⁰ Pa⁻¹,
  α = 2.07·10⁻⁴ K⁻¹, c_p = 4181.8 J/(kg K), T = 293.15 K. The result (≈ 1482.34 m/s) lies inside the bar.
* Excluded: Newton's isothermal value 1/√(ρ κ_T) ≈ 1477.5 m/s.
* Worked numbers: Sabine's constant 24 ln 10 / 343, the Doppler shifts of a 440 Hz source at 30 m/s, and
  Lighthill's eighth-power law.
-/

namespace WikiPhysics.OutlineOfAcoustics

axiom cWater : ℝ
axiom cWater_measured : (pm 1482.3 0.1).mem cWater

noncomputable def gammaW : ℝ := 1 + 293.15 * (2.07e-4) ^ 2 / (998.21 * 4181.8 * 4.589e-10)

noncomputable def cLaplace : ℝ := Real.sqrt (gammaW / (998.21 * 4.589e-10))
noncomputable def cNewton : ℝ := Real.sqrt (1 / (998.21 * 4.589e-10))

theorem gamma_value : 1.00655 < gammaW ∧ gammaW < (1.00657 : ℝ) := by
  unfold gammaW; constructor <;> norm_num

theorem laplace_within_error_bar : (pm 1482.3 0.1).mem cLaplace := by
  unfold cLaplace gammaW
  constructor
  · change (1482.3:ℝ) - 0.1 ≤ _
    apply le_of_lt; apply Real.lt_sqrt_of_sq_lt; norm_num
  · change _ ≤ (1482.3:ℝ) + 0.1
    apply le_of_lt; rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem newton_excluded : ¬ (pm 1482.3 0.1).mem cNewton := by
  rintro ⟨h, _⟩
  change (1482.3:ℝ) - 0.1 ≤ cNewton at h
  have : cNewton < 1477.6 := by
    unfold cNewton; rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- Any measured value is at least 4.5 m/s above Newton's isothermal value. -/
theorem adiabatic_correction_seen : cNewton + 4.5 < cWater := by
  obtain ⟨h, _⟩ := cWater_measured
  change (1482.3:ℝ) - 0.1 ≤ cWater at h
  have : cNewton < 1477.6 := by
    unfold cNewton; rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- Sabine's constant, with ln 10 ∈ (2.302585, 2.302586): between 0.1611 and 0.1612 s/m. -/
theorem sabine_constant : (0.1611 : ℝ) < 24 * 2.302585 / 343 ∧ (24 * 2.302586 / 343 : ℝ) < 0.1612 := by
  constructor <;> norm_num

/-- A 12,000 m³ hall with 1000 m² of absorption: T60 between 1.93 and 1.94 s. -/
theorem hall : (1.93 : ℝ) ≤ 0.161 * 12000 / 1000 ∧ (0.161 * 12000 / 1000 : ℝ) < 1.94 := by
  constructor <;> norm_num

/-- Doppler: 440·343/313 ∈ (482.1, 482.2), 440·343/373 ∈ (404.6, 404.7), ratio close to 2^(3/12). -/
theorem doppler : (482.1 : ℝ) < 440 * 343 / 313 ∧ (440 * 343 / 313 : ℝ) < 482.2 ∧
    (404.6 : ℝ) < 440 * 343 / 373 ∧ (440 * 343 / 373 : ℝ) < 404.7 ∧
    (373 / 313 : ℝ) ^ 4 > 2 ∧ (373 / 313 : ℝ) ^ 4 < 2.02 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Lighthill: doubling the jet speed multiplies the power by 256; a 20 % reduction leaves 0.17 of it. -/
theorem lighthill : (2 : ℝ) ^ 8 = 256 ∧ (0.167 : ℝ) < 0.8 ^ 8 ∧ (0.8 : ℝ) ^ 8 < 0.168 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

end WikiPhysics.OutlineOfAcoustics
