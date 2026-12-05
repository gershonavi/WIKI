import WikiPhysics.Basic

/-!
# Electrostatic generator

Checks for the Hebrew article "מחולל אלקטרוסטטי":

* a charged sphere: `V = Q/(4πε₀R)` and `E = Q/(4πε₀R²)`, so `E = V/R` at the surface;
  the maximum voltage is `E_b R`;
* with the measured breakdown field of air (axiom with error bar), a 15 cm sphere reaches
  400–500 kV;
* belt current: charge density at the breakdown limit `ε₀E_b` (`σ ≈ 27 µC/m²`) on a 0.3 m belt
  moving at 20 m/s carries about 0.16 mA;
* Bennet's doubler: 20 doublings multiply a seed charge by more than 10⁶;
* Kelvin's water dropper: `q(t) = q₀ e^{kt}` solves `dq/dt = k q`;
* energy in a charged capacitor `½CV²`.
-/

namespace WikiPhysics.ElectrostaticGenerator

open WikiPhysics

/-- Surface field of a sphere equals `V/R`. -/
theorem sphere_field (Q ε₀ R : ℝ) (hε : ε₀ ≠ 0) (hR : R ≠ 0) :
    Q / (4 * Real.pi * ε₀ * R ^ 2) = (Q / (4 * Real.pi * ε₀ * R)) / R := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp <;> ring

/-- Dielectric strength of dry air at 1 atm, V/m (typical value with a generous bar). -/
axiom Eair : ℝ
axiom Eair_bar : (pm 3.0e6 0.3e6).mem Eair

/-- A sphere of radius 0.15 m: `V_max = E_b R` between 400 kV and 500 kV. -/
theorem vdg_small : (4e5 : ℝ) < Eair * 0.15 ∧ Eair * 0.15 < 5e5 := by
  obtain ⟨h1, h2⟩ := Eair_bar
  simp only [pm] at h1 h2
  constructor <;> linarith

/-- Belt current `I = σ w v` with `σ = ε₀ E_b` (`ε₀ = 8.854e-12`, `E_b = 3e6`), `w = 0.3`,
`v = 20`: between 0.15 and 0.17 mA. -/
theorem belt_current : (1.5e-4 : ℝ) < 8.854e-12 * 3e6 * 0.3 * 20 ∧
    (8.854e-12 : ℝ) * 3e6 * 0.3 * 20 < 1.7e-4 := by
  constructor <;> norm_num

/-- Bennet's doubler. -/
theorem doubler : (10 : ℕ) ^ 6 < 2 ^ 20 := by norm_num

/-- Kelvin's water dropper: exponential growth of the charge. -/
theorem water_dropper (q₀ k t : ℝ) :
    HasDerivAt (fun s => q₀ * Real.exp (k * s)) (k * (q₀ * Real.exp (k * t))) t := by
  have h1 : HasDerivAt (fun s => k * s) k t := by
    simpa using (hasDerivAt_id t).const_mul k
  have h2 := (h1.exp).const_mul q₀
  convert h2 using 1
  ring

/-- Energy stored in a capacitor: integrating `V dq = (q/C) dq` from 0 to `Q = CV` gives
`Q²/(2C) = ½ C V²`. -/
theorem capacitor_energy (C V : ℝ) (hC : C ≠ 0) : (C * V) ^ 2 / (2 * C) = 1 / 2 * C * V ^ 2 := by
  field_simp <;> ring

/-- Spark length in a uniform field: 100 kV at 3 MV/m is about 3.3 cm. -/
theorem spark_gap : (0.033 : ℝ) < 1e5 / 3e6 ∧ (1e5 : ℝ) / 3e6 < 0.034 := by
  constructor <;> norm_num

end WikiPhysics.ElectrostaticGenerator
