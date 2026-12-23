import WikiPhysics.Basic

/-!
# Angular momentum of light — photon spin measured by torque, and worked OAM numbers

* Experimental axiom: Holbourn (Nature 137, 31, 1936), torque of circularly polarised light on a
  suspended half-wave plate: the angular momentum per photon is k·ħ with k = 1.05 ± 0.15.
* within_error_bar: k = 1 (spin ħ per photon of circularly polarised light) lies inside the bar.
  Exclusions: k = 1/2 and k = 2 are outside. The bar is ±15 %, so the test is coarse, but it is a
  direct mechanical measurement.
* Theory (arithmetic): torque per watt τ/P = σ/ω = λ/(2πc) for λ = 1064 nm (c exact);
  the step of a spiral phase plate h = ℓλ/(n − 1); q-plate charge 2q; J/E = (σ + ℓ)/ω.
-/

namespace WikiPhysics.AngularMomentumOfLight

def holbourn1936 : Bar := ⟨1.05 - 0.15, 1.05 + 0.15⟩

axiom kSpin : ℝ
axiom kSpin_measured : holbourn1936.mem kSpin

theorem within_error_bar : holbourn1936.mem 1 := by
  constructor <;> norm_num [holbourn1936]

theorem half_excluded : ¬ holbourn1936.mem (1/2) := by
  rintro ⟨h, _⟩
  have h' : (1.05 - 0.15 : ℝ) ≤ 1/2 := h
  norm_num at h'

theorem two_excluded : ¬ holbourn1936.mem 2 := by
  rintro ⟨_, h⟩
  have h' : (2 : ℝ) ≤ 1.05 + 0.15 := h
  norm_num at h'

/-- Torque per watt of absorbed circularly polarised light: λ/(2πc) ∈ [5.64, 5.66] × 10⁻¹⁶ N·m/W
for λ = 1064 nm. -/
theorem torque_per_watt :
    (5.64e-16 : ℝ) ≤ 1.064e-6 / (2 * Real.pi * 299792458) ∧
    1.064e-6 / (2 * Real.pi * 299792458) ≤ (5.66e-16 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hpos : (0 : ℝ) < 2 * Real.pi * 299792458 := by positivity
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith

/-- Spiral phase plate for ℓ = 1, λ = 633 nm, n = 1.46: step height ℓλ/(n−1) ≈ 1.376 µm. -/
theorem spiral_plate_step_approx :
    (1.376e-6 : ℝ) ≤ 633e-9 / (1.46 - 1) ∧ 633e-9 / (1.46 - 1) ≤ (1.377e-6 : ℝ) := by
  constructor <;> norm_num

/-- q-plate: charge ±2q; q = 1/2 gives ℓ = ±1. -/
theorem qplate : 2 * (1/2 : ℝ) = 1 := by norm_num

/-- For a photon with helicity σ and OAM ℓ: J/E = (σ + ℓ)ħ/(ħω) = (σ + ℓ)/ω. -/
theorem j_over_e (σ l hbar ω : ℝ) (hh : hbar ≠ 0) (hw : ω ≠ 0) :
    (σ + l) * hbar / (hbar * ω) = (σ + l) / ω := by
  field_simp

end WikiPhysics.AngularMomentumOfLight
