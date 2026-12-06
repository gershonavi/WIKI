import WikiPhysics.Basic

/-!
# Mechanical shock — worked numbers

* drop from 1 m: v = √(2gh) ≈ 4.43 m/s; with restitution e = ½ the velocity change is 1.5 v;
* half-sine pulse: Δv = 2AT/π, so A = πΔv/(2T): 2 ms → ≈ 532 g, 20 ms → ≈ 53 g;
* Head Injury Criterion: a constant 100 g for 10 ms gives HIC = 0.01 · 100^2.5 = 1000;
* water hammer (Joukowsky) Δp = ρ c Δv;
* a shock mount of natural frequency f_n turns a short impulse Δv into a peak Δv·ω_n;
* air cushions: the stiffness is the adiabatic γp (Laplace), confirmed by the speed of sound.
-/

namespace WikiPhysics.ShockMechanics

/-- Impact speed after a 1 m drop: v² = 2 g h = 19.6133, v ∈ (4.428, 4.429). -/
theorem drop_speed : (4.428 : ℝ) ^ 2 < 2 * 9.80665 * 1 ∧ 2 * 9.80665 * (1 : ℝ) < 4.429 ^ 2 := by
  constructor <;> norm_num

/-- Velocity change with rebound: Δv = v + e v = (1 + e) v. -/
theorem rebound (v e : ℝ) : v - (-(e * v)) = (1 + e) * v := by ring

/-- Half-sine pulse A sin(πt/T): its area is ∫₀ᵀ A sin(πt/T) dt = 2AT/π, so the peak needed for
a given Δv is A = πΔv/(2T). With Δv = 6.643 m/s: T = 2 ms → A/g ∈ (531, 533). -/
theorem half_sine_peak_2ms (p : ℝ) (h1 : 3.14159 < p) (h2 : p < 3.1416) :
    (531 : ℝ) < p * 6.643 / (2 * 0.002) / 9.80665 ∧ p * 6.643 / (2 * 0.002) / 9.80665 < (533 : ℝ) := by
  constructor
  · rw [lt_div_iff₀ (by norm_num), lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num), div_lt_iff₀ (by norm_num)]; nlinarith

/-- Ten times the duration, one tenth the peak: A(T) · T is fixed by Δv. -/
theorem cushioning (dv T : ℝ) (hT : T ≠ 0) :
    (Real.pi * dv / (2 * (10 * T))) = (Real.pi * dv / (2 * T)) / 10 := by
  ring

/-- HIC for a constant 100 g over 10 ms: 0.01 · (100² · √100) = 1000. -/
theorem hic_example : (0.01 : ℝ) * (100 ^ 2 * Real.sqrt 100) = 1000 := by
  have : Real.sqrt 100 = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [this]; norm_num

/-- Joukowsky: ρ c Δv = 1000 · 1480 · 4.4287 ∈ (6.55, 6.56) MPa. -/
theorem joukowsky : (6.55e6 : ℝ) < 1000 * 1480 * 4.4287 ∧ (1000 : ℝ) * 1480 * 4.4287 < 6.56e6 := by
  constructor <;> norm_num

/-- Impulse response of a mount: x(t) = (Δv/ω) sin ωt, so the peak acceleration ω²·(Δv/ω) = Δv ω. -/
theorem mount_peak (dv ω : ℝ) (hω : ω ≠ 0) : ω ^ 2 * (dv / ω) = dv * ω := by
  rw [mul_div_assoc', div_eq_iff hω]; ring

/-- Air cushion 0.1 m² × 0.1 m under 10 kg: adiabatic stiffness γpA/H = 141 855 N/m, ω² = k/m. -/
theorem air_cushion : (1.4 : ℝ) * 101325 * 0.1 / 0.1 = 141855 ∧ (101325 : ℝ) * 0.1 / 0.1 = 101325 := by
  constructor <;> norm_num

/-- Speed of sound with the adiabatic modulus (γ = 7/5) at 0 °C: c² ∈ (331.31², 331.33²). -/
noncomputable def cAdiabatic : ℝ := Real.sqrt (1.4 * 8.314462618 * 273.15 / 0.0289645)
noncomputable def cIsothermal : ℝ := Real.sqrt (8.314462618 * 273.15 / 0.0289645)

theorem cAdiabatic_bounds : (331.31 : ℝ) < cAdiabatic ∧ cAdiabatic < 331.33 := by
  unfold cAdiabatic
  constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

/-- Wong (1986): 331.29 ± 0.04 m/s in dry standard air at 0 °C. -/
axiom cAir : ℝ
axiom cAir_measured : (pm 331.29 0.04).mem cAir

/-- Fast compressions are adiabatic: γp is the right cushion stiffness. -/
theorem adiabatic_within_error_bar : (pm 331.29 0.04).mem cAdiabatic := by
  obtain ⟨h1, h2⟩ := cAdiabatic_bounds
  constructor
  · change (331.29 : ℝ) - 0.04 ≤ _; linarith
  · change _ ≤ (331.29 : ℝ) + 0.04; linarith

/-- The isothermal modulus p (Newton) gives < 281 m/s and is excluded. -/
theorem isothermal_excluded : ¬ (pm 331.29 0.04).mem cIsothermal := by
  have : cIsothermal < 281 := by
    unfold cIsothermal; exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rintro ⟨h1, h2⟩
  change (331.29 : ℝ) - 0.04 ≤ _ at h1
  linarith

end WikiPhysics.ShockMechanics
