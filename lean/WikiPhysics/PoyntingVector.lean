import WikiPhysics.Basic

/-!
# Poynting vector — וקטור פוינטינג

* `product_rule_identity`: div(E × H) = H·curl E − E·curl H, as an algebraic identity in the partial derivatives of the components
  (the product rule for each component has already been applied; differentiability is not discussed).
* `coax_power`: integrating S over the gap of a coaxial cable gives V·I. `wire_heat`: flux into a resistive wire is I²R.
* `capacitor`, `field_angular_momentum`: the two bookkeeping examples.
* `solar_constant`: axiom, 1360.8 ± 0.5 W/m² (Kopp and Lean 2011, published bar). `solar_pressure`, `solar_field` follow from it.
* The impedance of vacuum is taken as 376.7303 Ω (CODATA 2022, rounded).
-/

namespace WikiPhysics.PoyntingVector

noncomputable section

/-- `Eij` is the derivative of component i of E along axis j. -/
theorem product_rule_identity (E1 E2 E3 H1 H2 H3 E12 E13 E21 E23 E31 E32 H12 H13 H21 H23 H31 H32 : ℝ) :
    ((E21 * H3 + E2 * H31) - (E31 * H2 + E3 * H21)) + ((E32 * H1 + E3 * H12) - (E12 * H3 + E1 * H32))
      + ((E13 * H2 + E1 * H23) - (E23 * H1 + E2 * H13))
    = (H1 * (E32 - E23) + H2 * (E13 - E31) + H3 * (E21 - E12))
      - (E1 * (H32 - H23) + E2 * (H13 - H31) + E3 * (H21 - H12)) := by ring

theorem coax_power (V I a b : ℝ) (ha : 0 < a) (hab : a < b) :
    V * I / Real.log (b / a) * ∫ r in a..b, r⁻¹ = V * I := by
  have hb : 0 < b := lt_trans ha hab
  have hl : 0 < Real.log (b / a) := Real.log_pos (by rw [lt_div_iff₀ ha]; linarith)
  rw [integral_inv_of_pos ha hb]
  exact div_mul_cancel₀ _ hl.ne'

theorem coax_integrand (V I L r : ℝ) (hr : r ≠ 0) (hL : L ≠ 0) :
    V / (r * L) * (I / (2 * Real.pi * r)) * (2 * Real.pi * r) = V * I / L * r⁻¹ := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  first | (field_simp; ring) | field_simp

theorem wire_heat (I R l a : ℝ) (hl : l ≠ 0) (ha : a ≠ 0) :
    I * R / l * (I / (2 * Real.pi * a)) * (2 * Real.pi * a * l) = I ^ 2 * R := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  first | (field_simp; ring) | field_simp

theorem capacitor (e0 E E' R d : ℝ) :
    E * (1 / 2 * e0 * R * E') * (2 * Real.pi * R * d) = (1 / 2 * e0 * (2 * E * E')) * (Real.pi * R ^ 2 * d) := by
  ring

theorem phasor_product (x p : ℝ) :
    Real.cos x * Real.cos (x - p) = 1 / 2 * Real.cos p + 1 / 2 * Real.cos (x + (x - p)) := by
  have h : Real.cos p = Real.cos (x - (x - p)) := by congr 1; ring
  rw [h, Real.cos_sub x (x - p), Real.cos_add x (x - p)]
  ring

theorem field_angular_momentum (Q B l a b : ℝ) (hl : l ≠ 0) :
    Q * B / (2 * Real.pi * l) * (Real.pi * (b ^ 2 - a ^ 2) * l) = 1 / 2 * Q * B * (b ^ 2 - a ^ 2) := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  first | (field_simp; ring) | field_simp

theorem torque_integral (a b : ℝ) : ∫ r in a..b, r = (b ^ 2 - a ^ 2) / 2 := integral_id

axiom solar : ℝ
axiom solar_constant : |solar - 1360.8| ≤ 0.5

theorem solar_field (E0 : ℝ) (h0 : 0 < E0) (h : E0 ^ 2 = 2 * 376.7303 * solar) : 1012 < E0 ∧ E0 < 1013 := by
  have hs := abs_le.mp solar_constant
  constructor
  · by_contra hc
    push_neg at hc
    nlinarith [hs.1, hs.2]
  · by_contra hc
    push_neg at hc
    nlinarith [hs.1, hs.2]

/-- pressure on an absorber in micropascal -/
theorem solar_pressure : (4.53 : ℝ) < solar / 299.792458 ∧ solar / 299.792458 < (4.55 : ℝ) := by
  have hs := abs_le.mp solar_constant
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith [hs.1]
  · rw [div_lt_iff₀ (by norm_num)]; linarith [hs.2]

theorem wire_numbers : |(0.0535 * 1592 : ℝ) - 85.1| < 0.1 := by rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.PoyntingVector
