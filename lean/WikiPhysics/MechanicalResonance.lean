import WikiPhysics.Basic

/-!
# Mechanical resonance (תהודה מכנית)

* Driven damped oscillator, u = ω²: the squared denominator
  D(u) = (ω₀² − u)² + 4ζ²ω₀²u has derivative −2(ω₀² − u) + 4ζ²ω₀², zero at
  u = ω₀²(1 − 2ζ²); there D = 4ζ²ω₀⁴(1 − ζ²).
* At ω = ω₀ the amplitude is F₀/(2mζω₀²) = Q·F₀/k with Q = 1/(2ζ).
* Seconds pendulum: L = g/π² lies between 0.993 and 0.994 m for g = 9.80665.
* Large-amplitude correction 1 + θ₀²/16: at 20° the period is longer by 0.76 %.
* Quartz watch: 32768 = 2¹⁵, fifteen halvings give one tick per second.
* Tacoma Narrows (1940): vortex shedding St·U/D = 0.11·19/2.4 ≈ 0.87 Hz is outside the observed
  torsional band 0.18–0.24 Hz — forced resonance with the wake is excluded.
-/

namespace WikiPhysics.MechanicalResonance

open Real

/-! ## Driven damped oscillator -/

/-- Squared denominator of the amplitude, as a function of u = ω². -/
def D (ω₀ ζ u : ℝ) : ℝ := (ω₀ ^ 2 - u) ^ 2 + 4 * ζ ^ 2 * ω₀ ^ 2 * u

theorem D_deriv (ω₀ ζ u : ℝ) :
    HasDerivAt (D ω₀ ζ) (-2 * (ω₀ ^ 2 - u) + 4 * ζ ^ 2 * ω₀ ^ 2) u := by
  have h1 : HasDerivAt (fun x : ℝ => (ω₀ ^ 2 - x) ^ 2) (2 * (ω₀ ^ 2 - u) * (-1)) u := by
    have := ((hasDerivAt_id u).const_sub (ω₀ ^ 2)).pow 2
    simpa using this
  have h2 : HasDerivAt (fun x : ℝ => 4 * ζ ^ 2 * ω₀ ^ 2 * x) (4 * ζ ^ 2 * ω₀ ^ 2) u := by
    simpa using (hasDerivAt_id u).const_mul (4 * ζ ^ 2 * ω₀ ^ 2)
  convert h1.add h2 using 1
  ring

/-- The derivative vanishes at u = ω₀²(1 − 2ζ²): the amplitude peak sits below ω₀. -/
theorem peak_location (ω₀ ζ : ℝ) :
    -2 * (ω₀ ^ 2 - ω₀ ^ 2 * (1 - 2 * ζ ^ 2)) + 4 * ζ ^ 2 * ω₀ ^ 2 = 0 := by ring

theorem D_at_peak (ω₀ ζ : ℝ) :
    D ω₀ ζ (ω₀ ^ 2 * (1 - 2 * ζ ^ 2)) = 4 * ζ ^ 2 * ω₀ ^ 4 * (1 - ζ ^ 2) := by
  unfold D; ring

/-- At ω = ω₀: D = 4ζ²ω₀⁴, so A = (F₀/m)/(2ζω₀²) = (1/(2ζ))·F₀/k with k = mω₀². -/
theorem D_at_natural (ω₀ ζ : ℝ) : D ω₀ ζ (ω₀ ^ 2) = (2 * ζ * ω₀ ^ 2) ^ 2 := by
  unfold D; ring

theorem amplitude_Q (F₀ m ω₀ ζ : ℝ) (hm : m ≠ 0) (hω : ω₀ ≠ 0) (hζ : ζ ≠ 0) :
    F₀ / m / (2 * ζ * ω₀ ^ 2) = 1 / (2 * ζ) * (F₀ / (m * ω₀ ^ 2)) := by
  field_simp

/-- Static limit u = 0: D = ω₀⁴, amplitude F₀/k. -/
theorem D_static (ω₀ ζ : ℝ) : D ω₀ ζ 0 = (ω₀ ^ 2) ^ 2 := by unfold D; ring

/-! ## Pendulums and clocks -/

/-- Seconds pendulum (half-period 1 s, period 2 s): 2 = 2π√(L/g) ⇔ L = g/π². -/
theorem seconds_pendulum_length :
    0.993 < (9.80665 : ℝ) / π ^ 2 ∧ (9.80665 : ℝ) / π ^ 2 < 0.994 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp : 0 < π ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-- Period correction θ₀²/16 at θ₀ = 20° = π/9: between 0.0076 and 0.0077. -/
theorem amplitude_correction_20deg :
    0.0076 < (π / 9) ^ 2 / 16 ∧ (π / 9) ^ 2 / 16 < 0.0077 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor <;> nlinarith

/-- A quartz tuning fork at 32768 Hz: fifteen divide-by-two stages give 1 Hz. -/
theorem quartz_divider : (2 : ℕ) ^ 15 = 32768 := by norm_num

/-! ## Tacoma Narrows Bridge -/

/-- Observed torsional frequency: 12–14 cycles per minute, taken as the band 0.18–0.24 Hz. -/
axiom f_torsion : ℝ
axiom f_torsion_bar : (Bar.mk 0.18 0.24).mem f_torsion

/-- Kármán vortex shedding from the 2.4 m deep deck in a 19 m/s wind, Strouhal number 0.11. -/
noncomputable def f_vortex : ℝ := 0.11 * 19 / 2.4

theorem f_vortex_value : 0.87 < f_vortex ∧ f_vortex < 0.88 := by
  unfold f_vortex; constructor <;> norm_num

/-- Forced resonance with the vortex street is excluded. -/
theorem vortex_resonance_excluded : ¬ (Bar.mk 0.18 0.24).mem f_vortex := by
  unfold Bar.mem f_vortex; norm_num

theorem vortex_much_faster : 3 * f_torsion < f_vortex := by
  have := f_torsion_bar; unfold Bar.mem at this
  have := f_vortex_value; linarith [this.1]

end WikiPhysics.MechanicalResonance
