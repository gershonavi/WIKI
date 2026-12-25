import Mathlib

/-!
# Energy flux density (Umov and Poynting vectors)

No experimental axiom: the file checks the article's derivations and worked numbers
(solar constant 1361 W/m² and Earth–Sun distance 1.496e11 m are used as inputs).

* 1D continuity: a pulse `w = f(x - c t)` with flux `S = c f(x - c t)` satisfies
  `∂w/∂t + ∂S/∂x = 0`.
* Current-carrying wire: inward Poynting flux through the surface equals `V I`.
* Sunlight: field amplitude, luminosity of the Sun, radiation pressure.
* Sound at 60 dB: pressure amplitude.
-/

namespace WikiPhysics.EnergyFluxDensity

open Real

def cLight : ℝ := 299792458
def eps0 : ℝ := 8.8541878128e-12

/-- Energy continuity for a travelling pulse. -/
theorem pulse_continuity (f f' : ℝ → ℝ) (hf : ∀ y, HasDerivAt f (f' y) y) (c x t : ℝ) :
    HasDerivAt (fun t => f (x - c * t)) (-c * f' (x - c * t)) t ∧
    HasDerivAt (fun x => c * f (x - c * t)) (c * f' (x - c * t)) x ∧
    -c * f' (x - c * t) + c * f' (x - c * t) = 0 := by
  refine ⟨?_, ?_, by ring⟩
  · have h1 : HasDerivAt (fun t => x - c * t) (-c) t := by
      simpa using ((hasDerivAt_id t).const_mul c).const_sub x
    have := (hf (x - c * t)).comp t h1
    convert this using 1
    ring
  · have h1 : HasDerivAt (fun x => x - c * t) 1 x := by
      simpa using (hasDerivAt_id x).sub_const (c * t)
    have := ((hf (x - c * t)).comp x h1).const_mul c
    convert this using 1
    ring

/-- Wire of radius a, length L: `S = (V/L)(I/(2πa))` times the surface `2πaL` is `V I`. -/
theorem wire_power (V I a L : ℝ) (ha : a ≠ 0) (hL : L ≠ 0) :
    (V / L) * (I / (2 * π * a)) * (2 * π * a * L) = V * I := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Sunlight: `E0 = √(2 I / (c ε0)) ∈ (1012, 1013)` V/m for I = 1361 W/m². -/
theorem sunlight_field : (1012:ℝ) < Real.sqrt (2 * 1361 / (cLight * eps0)) ∧
    Real.sqrt (2 * 1361 / (cLight * eps0)) < 1013 := by
  unfold cLight eps0
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Solar luminosity `4π r² I ∈ (3.82, 3.84) × 10²⁶ W`. -/
theorem solar_luminosity : (3.82e26:ℝ) < 1361 * (4 * π * (1.496e11) ^ 2) ∧
    1361 * (4 * π * (1.496e11) ^ 2) < 3.84e26 := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  constructor <;> nlinarith

/-- Radiation pressure on an absorbing surface `I / c ∈ (4.53, 4.55) μPa`. -/
theorem radiation_pressure : (4.53e-6:ℝ) < 1361 / cLight ∧ 1361 / cLight < 4.55e-6 := by
  unfold cLight; constructor <;> norm_num

/-- Plane sound wave, I = 10⁻⁶ W/m² (60 dB), ρc = 412.972 Pa·s/m:
pressure amplitude `√(2 ρ c I) ∈ (0.0287, 0.0288)` Pa. -/
theorem sound_pressure : (0.0287:ℝ) < Real.sqrt (2 * 412.972 * 1e-6) ∧
    Real.sqrt (2 * 412.972 * 1e-6) < 0.0288 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Window: U = 1/(0.13 + 0.04 + 0.004/0.8) W/(m² K); at ΔT = 20 K, q = 800/7 ≈ 114 W/m². -/
theorem window_flux : 20 / ((13:ℝ) / 100 + 4 / 100 + (4 / 1000) / (8 / 10)) = 800 / 7 := by
  norm_num

end WikiPhysics.EnergyFluxDensity
