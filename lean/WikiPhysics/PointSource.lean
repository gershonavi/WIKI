import WikiPhysics.Basic

/-!
# Point source (מקור נקודתי)

* **Inverse square.** The flux through a sphere is P = I·4πr²; doubling r divides I by 4.
  A 1 W isotropic sound source at 10 m: I = 1/(400π) W/m², between 7.95·10⁻⁴ and 7.96·10⁻⁴,
  i.e. 10·log₁₀(I/10⁻¹²) ≈ 89 dB; each doubling of distance is 10·log₁₀4 ≈ 6.02 dB.
* **Point or resolved?** Diffraction limit 1.22λ/D for Hubble (D = 2.4 m, λ = 550 nm):
  between 0.0576 and 0.0577 arcsec — about the angular diameter of Betelgeuse.
* **Calibration source.** ¹³⁷Cs, 37 kBq, 85.1 % gamma yield: photon flux at 1 m between
  0.250 and 0.251 photons per cm² per second.
* **Rankine half-body.** A 3D source Q in a uniform stream U has its stagnation point at
  a = √(Q/(4πU)); for Q = 0.01 m³/s, U = 1 m/s: between 2.82 and 2.83 cm.
* **Steady heat point source** ΔT = P/(4πkr): 1 W in soil (k = 1 W/m K) at 0.1 m, between 0.795 and 0.796 K.
* **Testing the inverse square law.** Williams, Faller & Hill (1971), Coulomb's law as 1/r^{2+ε}:
  ε = (2.7 ± 3.1)·10⁻¹⁶. A point source with an exact inverse square (ε = 0) is inside;
  ε = 10⁻¹⁵ and Cavendish's 1773 bound |ε| ≤ 0.02 are far outside.
-/

namespace WikiPhysics.PointSource

open Real

theorem inverse_square (P r : ℝ) (hr : r ≠ 0) : P / (4 * π * (2 * r) ^ 2) = (P / (4 * π * r ^ 2)) / 4 := by
  have hp : π ≠ 0 := Real.pi_ne_zero
  field_simp; ring

theorem sound_10m : (7.95e-4 : ℝ) < 1 / (4 * π * 10 ^ 2) ∧ 1 / (4 * π * 10 ^ 2) < 7.96e-4 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have hp : (0 : ℝ) < 4 * π * 10 ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem hubble_limit : (0.0576 : ℝ) < 1.22 * 550e-9 / 2.4 * 206264.806 ∧ 1.22 * 550e-9 / 2.4 * 206264.806 < (0.0577 : ℝ) := by
  norm_num

theorem cesium_flux : (0.250 : ℝ) < 37000 * 0.851 / (4 * π * 1e4) ∧ 37000 * 0.851 / (4 * π * 1e4) < 0.251 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have hp : (0 : ℝ) < 4 * π * 1e4 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem rankine_stagnation : (0.0282 : ℝ) < Real.sqrt (0.01 / (4 * π * 1)) ∧ Real.sqrt (0.01 / (4 * π * 1)) < 0.0283 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have hp : (0 : ℝ) < 4 * π * 1 := by positivity
  constructor
  · rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ hp]; nlinarith
  · rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ hp]; nlinarith

theorem soil_heat : (0.795 : ℝ) < 1 / (4 * π * 1 * 0.1) ∧ 1 / (4 * π * 1 * 0.1) < 0.796 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have hp : (0 : ℝ) < 4 * π * 1 * 0.1 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

axiom coulombExponent : ℝ
axiom coulombExponent_bar : (pm 2.7e-16 3.1e-16).mem coulombExponent

theorem exact_inverse_square_within_error_bar : (pm 2.7e-16 3.1e-16).mem 0 := by
  constructor <;> norm_num

theorem epsilon_1e15_excluded : ¬ (pm 2.7e-16 3.1e-16).mem 1e-15 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem cavendish_scale_excluded : ¬ (pm 2.7e-16 3.1e-16).mem 0.02 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

end WikiPhysics.PointSource
