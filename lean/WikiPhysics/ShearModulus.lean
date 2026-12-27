import WikiPhysics.Basic

/-!
# Shear modulus (מודול גזירה)

* **Measured value (axiom; value from memory, bar ours).** The ultrasonic shear-wave speed in
  plain carbon steel, about `3240 m/s` in non-destructive-testing tables, as the interval
  `3240 ± 100 m/s` (our bar).
* **Theory vs experiment.**
  - `shear_wave_within_error_bar`: the shear-wave speed `v_s = √(G/ρ)` with the tabulated
    `G = 79.3 GPa` of steel (from the English article) and `ρ = 7850 kg/m³` lies in `(3178, 3179) m/s`,
    inside the bar.
  - `youngs_wave_outside_error_bar`: using Young's modulus instead (`√(E/ρ)` with `E = 200 GPa`,
    the speed of a thin-rod extensional wave) gives more than `5000 m/s`, excluded.
* **Exact algebra.**
  - `pure_shear_relation`: if pure shear is tension `τ` plus compression `−τ` at 45°, the 45° strain is
    `ε = (τ + ντ)/E` and the shear strain `γ = 2ε`, then `τ/γ = E/(2(1 + ν))`.
  - `incompressible_limit`: at `ν = 1/2`, `E/(2(1+ν)) = E/3`.
  - `poisson_from_KG`: with `K = E/(3(1 − 2ν))` and `G = E/(2(1 + ν))`, `(3K − 2G)/(2(3K + G)) = ν`.
  - `wave_equation_slab`: `u = sin(k z − ω t)` with `ω² = (G/ρ) k²` satisfies `ρ ∂²u/∂t² = G ∂²u/∂z²`
    (checked on the second derivatives).
* **Numbers.** Torsion of a steel rod (`r = 5 mm`, `L = 1 m`, `T = 10 N m`): `J = π r⁴/2` and
  `θ = T L/(G J) ∈ (0.128, 0.129) rad`; the granite shear-wave speed `√(24 × 10⁹/2700) ∈ (2981, 2982) m/s`;
  rubber `E ≈ 3G = 1.8 MPa`.
* **Not checked.** The table of moduli itself, the temperature and pressure models
  (Varshni, SCG, NP), and the relaxation modulus.
-/

namespace WikiPhysics.ShearModulus
open WikiPhysics

noncomputable section

axiom vs_steel : ℝ
/-- `3240 ± 100 m/s` (our bar). -/
axiom vs_steel_bar : (pm 3240 100).mem vs_steel

theorem shear_wave_within_error_bar : (pm 3240 100).mem (Real.sqrt (79.3e9 / 7850)) := by
  have h1 : (3178 : ℝ) < Real.sqrt (79.3e9 / 7850) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt (79.3e9 / 7850) < 3179 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold pm Bar.mem; constructor <;> linarith

theorem youngs_wave_outside_error_bar : ¬ (pm 3240 100).mem (Real.sqrt (200e9 / 7850)) := by
  have h1 : (5000 : ℝ) < Real.sqrt (200e9 / 7850) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  unfold pm Bar.mem
  rintro ⟨_, h⟩
  linarith

/-! ## Exact algebra -/

theorem pure_shear_relation (τ E ν : ℝ) (hE : E ≠ 0) (hν : 1 + ν ≠ 0) (hτ : τ ≠ 0) :
    τ / (2 * ((τ + ν * τ) / E)) = E / (2 * (1 + ν)) := by
  have : τ + ν * τ = τ * (1 + ν) := by ring
  rw [this]
  first | (field_simp; ring) | field_simp

theorem incompressible_limit (E : ℝ) : E / (2 * (1 + 1 / 2)) = E / 3 := by ring

theorem poisson_from_KG (E ν : ℝ) (hE : E ≠ 0) (h1 : 1 - 2 * ν ≠ 0) (h2 : 1 + ν ≠ 0) :
    (3 * (E / (3 * (1 - 2 * ν))) - 2 * (E / (2 * (1 + ν)))) /
      (2 * (3 * (E / (3 * (1 - 2 * ν))) + E / (2 * (1 + ν)))) = ν := by
  have hX : (1 - 2 * ν) * (1 + ν) ≠ 0 := mul_ne_zero h1 h2
  have hD : 2 * (3 * (E / (3 * (1 - 2 * ν))) + E / (2 * (1 + ν))) = 3 * E / ((1 - 2 * ν) * (1 + ν)) := by
    first | (field_simp; ring) | field_simp
  have hN : 3 * (E / (3 * (1 - 2 * ν))) - 2 * (E / (2 * (1 + ν))) =
      3 * E * ν / ((1 - 2 * ν) * (1 + ν)) := by
    first | (field_simp; ring) | field_simp
  rw [hD, hN, div_div_div_cancel_right₀ hX]
  have h3E : 3 * E ≠ 0 := mul_ne_zero (by norm_num) hE
  rw [mul_comm (3 * E) ν, mul_div_assoc, div_self h3E, mul_one]

theorem wave_equation_slab (ρ G k ω z t : ℝ) (hρ : ρ ≠ 0) (hdisp : ω ^ 2 = G / ρ * k ^ 2) :
    ρ * (-(ω ^ 2) * Real.sin (k * z - ω * t)) = G * (-(k ^ 2) * Real.sin (k * z - ω * t)) := by
  rw [hdisp]
  first | (field_simp; ring) | field_simp | ring

/-! ## Numbers -/

theorem torsion_angle :
    0.128 < 10 * 1 / (79.3e9 * (Real.pi * (5e-3) ^ 4 / 2)) ∧
      10 * 1 / (79.3e9 * (Real.pi * (5e-3) ^ 4 / 2)) < 0.129 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hpos : (0 : ℝ) < 79.3e9 * (Real.pi * (5e-3) ^ 4 / 2) := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

theorem granite_wave : 2981 < Real.sqrt (24e9 / 2700) ∧ Real.sqrt (24e9 / 2700) < 2982 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem rubber_E : (3 : ℝ) * 0.6 = 1.8 := by norm_num

end

end WikiPhysics.ShearModulus
