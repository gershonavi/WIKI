import WikiPhysics.Basic

/-!
# Acoustic theory — c² = (∂p/∂ρ)_s tested on water: adiabatic, not isothermal

* Experimental axiom: speed of sound in pure water at 20 °C, c = 1482.36 ± 0.015 m/s
  (Del Grosso & Mader 1972).
* Within: the adiabatic bulk modulus K_s = ρc² with ρ = 998.207 kg/m³ lies in
  [2.19340, 2.19350]·10⁹ Pa for every c in the bar (propagation of the bar).
* Excluded: the isothermal speed √(1/(ρκ_T)) with the measured isothermal compressibility
  κ_T = 4.58858·10⁻¹⁰ Pa⁻¹ (Kell 1975): its square, 2.18324·10⁶ m²/s², is below 1482.345²,
  so c ≈ 1477.6 m/s is outside the bar. Sound in water is adiabatic — the derivative in
  c² = (∂p/∂ρ)_s must be taken at constant entropy, as the theory says.
* Calculations: γ = K_s κ_T between 1.0064 and 1.0066; for air, Newton's isothermal estimate
  √(RT/M) and Laplace's √(γRT/M) differ by √1.4.
-/

namespace WikiPhysics.AcousticTheory

axiom cWater : ℝ
axiom delGrossoMader : (pm 1482.36 0.015).mem cWater

theorem bulk_modulus_within_error_bar (c : ℝ) (hc : (pm 1482.36 0.015).mem c) :
    2.19340e9 ≤ 998.207 * c ^ 2 ∧ 998.207 * c ^ 2 ≤ 2.19350e9 := by
  unfold pm Bar.mem at hc; obtain ⟨h1, h2⟩ := hc
  constructor <;> nlinarith

theorem isothermal_excluded (c : ℝ) (hc : (pm 1482.36 0.015).mem c) :
    1 / (998.207 * 4.58858e-10) < c ^ 2 := by
  unfold pm Bar.mem at hc; obtain ⟨h1, _⟩ := hc
  have : (1 : ℝ) / (998.207 * 4.58858e-10) < 1482.345 ^ 2 := by
    rw [div_lt_iff₀ (by norm_num)]; norm_num
  nlinarith

theorem gamma_water (c : ℝ) (hc : (pm 1482.36 0.015).mem c) :
    1.0064 ≤ 998.207 * c ^ 2 * 4.58858e-10 ∧ 998.207 * c ^ 2 * 4.58858e-10 ≤ 1.0066 := by
  obtain ⟨h1, h2⟩ := bulk_modulus_within_error_bar c hc
  constructor <;> nlinarith

/-- Laplace / Newton: (γRT/M)/(RT/M) = γ. -/
theorem laplace_over_newton (g R T M : ℝ) (hR : R ≠ 0) (hT : T ≠ 0) (hM : M ≠ 0) :
    (g * R * T / M) / (R * T / M) = g := by
  field_simp <;> ring

/-- p′ = c²ρ′ and p′ = ρ₀∂φ/∂t give ρ′ = (ρ₀/c²)∂φ/∂t. -/
theorem density_from_potential (c ρ0 φt : ℝ) (hc : c ≠ 0) :
    c ^ 2 * (ρ0 / c ^ 2 * φt) = ρ0 * φt := by
  field_simp <;> ring

end WikiPhysics.AcousticTheory
