import WikiPhysics.Basic

/-!
# Isotropy (איזוטרופיה)

* **Measured values (axioms).** CMB monopole temperature `T₀ = 2.72548 ± 0.00057 K`
  (Fixsen 2009); CMB dipole amplitude `D = 3.36208 ± 0.00099 mK` and the velocity of the Sun
  relative to the CMB `v = 369.82 ± 0.11 km/s` (Planck 2018). Values recalled from memory of
  the published papers.
* **Theory vs experiment.** To first order in `v/c`, the Doppler effect turns an isotropic
  background into `T(θ) = T₀ (1 + (v/c) cos θ)`, so `v = c D/T₀`.
  `dipole_velocity_within_error_bar` proves `|c D/T₀ − v| < 0.31 km/s`. Caveat: Planck derived
  its velocity from the same dipole and `T₀`, so this checks the first-order Doppler formula and
  the arithmetic, not an independent measurement.
* **Exact mathematics.**
  - `isotropic_vector_C`: `1² + i² = 0`, so `x² + y²` is isotropic over `ℂ`;
    `isotropic_vector_minkowski`: `(1, 1)` is a null vector of `t² − x²`;
  - `commutes_with_quarter_turn`: a 2 × 2 matrix that commutes with the 90° rotation and is
    symmetric is a multiple of the identity (the 2-D isotropic rank-2 tensor);
  - `hemisphere_integral`: `∫₀^{π/2} sin θ cos θ dθ = 1/2`, the integral behind the one-sided
    flux `π I` of an isotropic field;
  - `volume_expansion`: `(1 + α)³ = 1 + 3α + 3α² + α³`;
  - `koh_angle`: `(1,0,0)·(1,1,1) / (1 · √3) = 1/√3` (the 54.7° sidewall of KOH etching).
* **Numbers.** `G = E/(2(1 + ν)) = 200/2.6 ∈ (76.92, 76.93)` GPa; Zener ratios
  `2 · 75.4/(168.4 − 121.4) ∈ (3.20, 3.21)` (Cu), `2 · 160/(523 − 203) = 1` (W);
  `n = 101325/(k_B · 300) ∈ (2.446, 2.447) × 10²⁵ m⁻³`; isotropic power density
  `1/(4π · 10⁶) ∈ (7.95, 7.97) × 10⁻⁸ W/m²`.
* **Not checked.** The mean speed 476 m/s and the wall flux, the Young's-modulus formula for
  cubic crystals, the elastic constants themselves (approximate, from memory), the 2.15 dBi
  of the dipole antenna, and the isotropy of the CMB fluctuations.
-/

namespace WikiPhysics.Isotropy
open WikiPhysics Real

noncomputable section

/-! ## Isotropic vectors -/

theorem isotropic_vector_C : (1 : ℂ) ^ 2 + Complex.I ^ 2 = 0 := by
  rw [Complex.I_sq]; ring

theorem isotropic_vector_minkowski : (1 : ℝ) ^ 2 - 1 ^ 2 = 0 := by norm_num

/-! ## Isotropic tensors in two dimensions -/

/-- Entries of `M R = R M` for `M = [[a, b], [c, d]]`, `R = [[0, −1], [1, 0]]`, plus symmetry
`b = c`, force `M = a I`. -/
theorem commutes_with_quarter_turn (a b c d : ℝ)
    (h : !![a, b; c, d] * !![0, -1; 1, 0] = !![0, -1; 1, 0] * !![a, b; c, d])
    (hs : b = c) : b = 0 ∧ c = 0 ∧ d = a := by
  have h11 := congrFun (congrFun h 0) 0
  have h12 := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h11 h12
  refine ⟨by linarith, by linarith, by linarith⟩

/-! ## Isotropic radiation -/

theorem hemisphere_integral : ∫ θ in (0 : ℝ)..(π / 2), sin θ * cos θ = 1 / 2 := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) (π / 2), HasDerivAt (fun x => sin x ^ 2 / 2) (sin x * cos x) x := by
    intro x _
    have := ((hasDerivAt_sin x).pow 2).div_const 2
    convert this using 1
    first | (simp; ring) | simp | ring | (norm_num; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_sin.mul continuous_cos).intervalIntegrable _ _)]
  simp [sin_pi_div_two]

theorem isotropic_power_density :
    (7.95e-8 : ℝ) < 1 / (4 * π * 1e6) ∧ 1 / (4 * π * 1e6) < 7.97e-8 := by
  have h1 := pi_gt_d4; have h2 := pi_lt_d4
  have hp : (0 : ℝ) < 4 * π * 1e6 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-! ## Materials -/

theorem volume_expansion (α : ℝ) : (1 + α) ^ 3 = 1 + 3 * α + 3 * α ^ 2 + α ^ 3 := by ring

theorem shear_modulus_steel : (76.92 : ℝ) < 200 / (2 * (1 + 0.3)) ∧ (200 : ℝ) / (2 * (1 + 0.3)) < 76.93 := by
  constructor <;> norm_num

theorem zener_copper : (3.20 : ℝ) < 2 * 75.4 / (168.4 - 121.4) ∧ (2 : ℝ) * 75.4 / (168.4 - 121.4) < 3.21 := by
  constructor <;> norm_num

theorem zener_tungsten : (2 : ℝ) * 160 / (523 - 203) = 1 := by norm_num

theorem koh_angle : ((1 : ℝ) * 1 + 0 * 1 + 0 * 1) / (1 * sqrt 3) = 1 / sqrt 3 := by ring

theorem gas_density : (2.446e25 : ℝ) < 101325 / (kB * 300) ∧ 101325 / (kB * 300) < 2.447e25 := by
  have hk : kB = 1.380649e-23 := rfl
  rw [hk]
  constructor <;> norm_num

/-! ## The CMB dipole -/

/-- CMB monopole temperature, K. -/
axiom T0 : ℝ
/-- Fixsen 2009: `2.72548 ± 0.00057 K`. -/
axiom T0_bar : (pm 2.72548 0.00057).mem T0
/-- CMB dipole amplitude, mK. -/
axiom D : ℝ
/-- Planck 2018: `3362.08 ± 0.99 μK`. -/
axiom D_bar : (pm 3.36208 0.00099).mem D
/-- Velocity of the Sun relative to the CMB, km/s. -/
axiom v : ℝ
/-- Planck 2018: `369.82 ± 0.11 km/s`. -/
axiom v_bar : (pm 369.82 0.11).mem v

/-- First-order Doppler prediction, km/s (`c` in km/s, `D` in mK, `T₀` in K). -/
def v_pred : ℝ := 299792.458 * (D / 1000) / T0

theorem dipole_velocity_within_error_bar : |v_pred - v| < 0.31 := by
  obtain ⟨t1, t2⟩ := T0_bar
  obtain ⟨d1, d2⟩ := D_bar
  obtain ⟨w1, w2⟩ := v_bar
  simp only [pm] at t1 t2 d1 d2 w1 w2
  have hT : 0 < T0 := by linarith
  have lo : (369.62 : ℝ) < v_pred := by
    unfold v_pred; rw [lt_div_iff₀ hT]; nlinarith
  have hi : v_pred < (370.01 : ℝ) := by
    unfold v_pred; rw [div_lt_iff₀ hT]; nlinarith
  rw [abs_sub_lt_iff]
  constructor <;> linarith

end

end WikiPhysics.Isotropy
