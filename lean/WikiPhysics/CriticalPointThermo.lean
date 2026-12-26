import WikiPhysics.Basic

/-!
# Critical point (thermodynamics) — נקודה קריטית (תרמודינמיקה)

Exact checks of the derivations in the article:
* `dp_hasDerivAt`: for the van der Waals pressure `p = R T/(v − b) − a/v²`, the derivative in
  `v` is `−R T/(v − b)² + 2a/v³`;
* `dp_zero_at_critical`, `d2p_zero_at_critical`, `p_at_critical`: at `v_c = 3b`,
  `T_c = 8a/(27 R b)` the first and second derivatives vanish and `p = a/(27 b²)`;
* `Zc_vdW`: the van der Waals critical compressibility factor is exactly `3/8`;
* `a_b_from_critical`: conversely, `b = R T_c/(8 p_c)` and `a = 27 R² T_c²/(64 p_c)` reproduce
  `T_c` and `p_c`;
* `reduced_form`: in reduced variables the equation becomes `8 T_r/(3 v_r − 1) − 3/v_r²`;
* `coexistence_equal_pressure`: in the mean-field expansion
  `p_r ≈ 1 + 4t − 6tω − (3/2)ω³`, the volumes `ω = ±s` with `s² = −4t` have equal pressure
  (the equal-area rule is then automatic by odd symmetry); `coexistence_example`: t = −0.01, s = 0.2;
* `fluct_example`: the number-fluctuation ratio `4(1 + t)/(9t)` at `t = 0.01` is in (44.88, 44.89);
* regular solution: `regsol_d2_zero`, `regsol_d3_zero` (critical point at x = 1/2, T = Ω/(2R)),
  `regsol_Tc_example` (Ω = 5 kJ/mol gives 300.6 K < T_c < 300.7 K);
* numbers for CO₂: `b_CO2_central`.

**Experimental axioms (our bars).** Critical constants of CO₂ around the Span–Wagner (1996)
reference values T_c = 304.1282 K, p_c = 7.3773 MPa, ρ_c = 467.6 kg/m³, with deliberately wide
bars chosen by us: T_c ∈ [304.10, 304.16] K, p_c ∈ [7.370, 7.385] MPa, ρ_c ∈ [466, 469] kg/m³.
`Zc_CO2_bounds` proves that the measured `Z_c = p_c M/(ρ_c R T_c)` lies in (0.27, 0.28), and
`vdW_Zc_outside_error_bar` that the van der Waals value 3/8 lies outside it.
The molar mass 44.0095 g/mol is taken as a definition.
-/

namespace WikiPhysics.CriticalPointThermo

noncomputable section

/-- van der Waals pressure (per mole). -/
def p (Rg a b v T : ℝ) : ℝ := Rg * T / (v - b) - a / v ^ 2
/-- its first derivative in `v`. -/
def dp (Rg a b v T : ℝ) : ℝ := -(Rg * T) / (v - b) ^ 2 + 2 * a / v ^ 3
/-- its second derivative in `v`. -/
def d2p (Rg a b v T : ℝ) : ℝ := 2 * (Rg * T) / (v - b) ^ 3 - 6 * a / v ^ 4

def vc (b : ℝ) : ℝ := 3 * b
def Tc (Rg a b : ℝ) : ℝ := 8 * a / (27 * Rg * b)
def pc (a b : ℝ) : ℝ := a / (27 * b ^ 2)

theorem dp_hasDerivAt (Rg a b v T : ℝ) (hv : v ≠ 0) (hvb : v - b ≠ 0) :
    HasDerivAt (fun w => p Rg a b w T) (dp Rg a b v T) v := by
  have h1 : HasDerivAt (fun w : ℝ => (w - b)⁻¹) (-1 / (v - b) ^ 2) v := by
    have := ((hasDerivAt_id v).sub_const b).inv hvb
    simpa using this
  have h2 : HasDerivAt (fun w : ℝ => (w ^ 2)⁻¹) (-(2 * v) / (v ^ 2) ^ 2) v := by
    have := (hasDerivAt_pow 2 v).inv (pow_ne_zero 2 hv)
    simpa using this
  have h3 := (h1.const_mul (Rg * T)).sub (h2.const_mul a)
  have hf : (fun w => p Rg a b w T) = fun w => Rg * T * (w - b)⁻¹ - a * (w ^ 2)⁻¹ := by
    funext w; unfold p; ring
  rw [hf]
  convert h3 using 1
  unfold dp
  first | (field_simp; ring) | field_simp

theorem dp_zero_at_critical (Rg a b : ℝ) (hR : Rg ≠ 0) (hb : b ≠ 0) :
    dp Rg a b (vc b) (Tc Rg a b) = 0 := by
  unfold dp vc Tc
  rw [show (3 * b - b) = 2 * b by ring]
  first | (field_simp; ring) | field_simp

theorem d2p_zero_at_critical (Rg a b : ℝ) (hR : Rg ≠ 0) (hb : b ≠ 0) :
    d2p Rg a b (vc b) (Tc Rg a b) = 0 := by
  unfold d2p vc Tc
  rw [show (3 * b - b) = 2 * b by ring]
  first | (field_simp; ring) | field_simp

theorem p_at_critical (Rg a b : ℝ) (hR : Rg ≠ 0) (hb : b ≠ 0) :
    p Rg a b (vc b) (Tc Rg a b) = pc a b := by
  unfold p vc Tc pc
  rw [show (3 * b - b) = 2 * b by ring]
  first | (field_simp; ring) | field_simp

/-- The van der Waals critical compressibility factor is 3/8. -/
theorem Zc_vdW (Rg a b : ℝ) (hR : Rg ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    pc a b * vc b / (Rg * Tc Rg a b) = 3 / 8 := by
  unfold pc vc Tc
  first | (field_simp; ring) | field_simp

/-- Constants fitted to the measured critical point reproduce it. -/
theorem a_b_from_critical (Rg T0 p0 : ℝ) (hR : Rg ≠ 0) (hT : T0 ≠ 0) (hp : p0 ≠ 0) :
    Tc Rg (27 * Rg ^ 2 * T0 ^ 2 / (64 * p0)) (Rg * T0 / (8 * p0)) = T0 ∧
    pc (27 * Rg ^ 2 * T0 ^ 2 / (64 * p0)) (Rg * T0 / (8 * p0)) = p0 := by
  unfold Tc pc
  constructor
  · first | (field_simp; ring) | field_simp
  · first | (field_simp; ring) | field_simp

/-- Reduced van der Waals equation. -/
theorem reduced_form (Rg a b vr Tr : ℝ) (hR : Rg ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hv : vr ≠ 0) (hv3 : 3 * vr - 1 ≠ 0) :
    p Rg a b (vr * vc b) (Tr * Tc Rg a b) / pc a b = 8 * Tr / (3 * vr - 1) - 3 / vr ^ 2 := by
  unfold p vc Tc pc
  have h1 : vr * (3 * b) - b = b * (3 * vr - 1) := by ring
  rw [h1]
  first | (field_simp; ring) | field_simp

/-- Mean-field expansion of the reduced pressure, `t = T_r − 1`, `ω = v_r − 1`. -/
def prMF (t ω : ℝ) : ℝ := 1 + 4 * t - 6 * t * ω - 3 / 2 * ω ^ 3

theorem coexistence_equal_pressure (t s : ℝ) (hs : s ^ 2 = -4 * t) :
    prMF t s = prMF t (-s) := by
  unfold prMF
  linear_combination (-3 * s) * hs

theorem coexistence_example : (0.2 : ℝ) ^ 2 = -4 * (-0.01) ∧
    prMF (-0.01) 0.2 = prMF (-0.01) (-0.2) ∧ prMF (-0.01) 0.2 = 0.96 := by
  unfold prMF
  norm_num

/-- Compressibility on the critical isochore: `∂p_r/∂ω = −6t` at `ω = 0`. -/
theorem slope_on_isochore (t : ℝ) :
    HasDerivAt (fun ω => prMF t ω) (-6 * t) 0 := by
  have hp := (hasDerivAt_pow 3 (0:ℝ)).const_mul (3 / 2 : ℝ)
  have hl := ((hasDerivAt_id' (0:ℝ)).const_mul (6 * t)).const_sub (1 + 4 * t)
  have h := hl.sub hp
  unfold prMF
  convert h using 1
  norm_num

theorem fluct_example : (44.88 : ℝ) < 4 * (1 + 0.01) / (9 * 0.01) ∧
    4 * (1 + 0.01) / (9 * 0.01) < (44.89 : ℝ) := by
  norm_num

/-! ## Regular solution: `g(x) = RT[x ln x + (1−x) ln(1−x)] + Ω x (1−x)` -/

/-- second derivative of the molar Gibbs energy of mixing -/
def g2 (Rg T Ω x : ℝ) : ℝ := Rg * T * (1 / x + 1 / (1 - x)) - 2 * Ω
/-- third derivative -/
def g3 (Rg T x : ℝ) : ℝ := Rg * T * (-1 / x ^ 2 + 1 / (1 - x) ^ 2)

theorem regsol_d2_zero (Rg Ω : ℝ) (hR : Rg ≠ 0) : g2 Rg (Ω / (2 * Rg)) Ω (1 / 2) = 0 := by
  unfold g2
  first | (field_simp; ring) | field_simp

theorem regsol_d3_zero (Rg T : ℝ) : g3 Rg T (1 / 2) = 0 := by
  unfold g3
  norm_num

theorem regsol_Tc_example : (300.6 : ℝ) < 5000 / (2 * R) ∧ 5000 / (2 * R) < 300.7 := by
  unfold R kB NA
  norm_num

/-! ## CO₂ -/

theorem b_CO2_central : (4.284e-5 : ℝ) < R * 304.1282 / (8 * 7.3773e6) ∧
    R * 304.1282 / (8 * 7.3773e6) < 4.285e-5 := by
  unfold R kB NA
  norm_num

/-- Measured critical temperature of CO₂ (K). -/
axiom TcCO2 : ℝ
/-- Our bar around the Span–Wagner value 304.1282 K. -/
axiom TcCO2_bar : (304.10 : ℝ) ≤ TcCO2 ∧ TcCO2 ≤ 304.16
/-- Measured critical pressure of CO₂ (Pa). -/
axiom pcCO2 : ℝ
/-- Our bar around 7.3773 MPa. -/
axiom pcCO2_bar : (7.370e6 : ℝ) ≤ pcCO2 ∧ pcCO2 ≤ 7.385e6
/-- Measured critical density of CO₂ (kg/m³). -/
axiom rhocCO2 : ℝ
/-- Our bar around 467.6 kg/m³. -/
axiom rhocCO2_bar : (466 : ℝ) ≤ rhocCO2 ∧ rhocCO2 ≤ 469

/-- Molar mass of CO₂, kg/mol. -/
def M_CO2 : ℝ := 0.0440095

/-- Measured critical compressibility factor. -/
def Zc_CO2 : ℝ := pcCO2 * M_CO2 / (rhocCO2 * R * TcCO2)

lemma R_bounds : (8.314 : ℝ) < R ∧ R < 8.315 := by
  unfold R kB NA
  norm_num

theorem Zc_CO2_bounds : (0.27 : ℝ) < Zc_CO2 ∧ Zc_CO2 < 0.28 := by
  obtain ⟨t1, t2⟩ := TcCO2_bar
  obtain ⟨p1, p2⟩ := pcCO2_bar
  obtain ⟨r1, r2⟩ := rhocCO2_bar
  obtain ⟨R1, R2⟩ := R_bounds
  have hρR_lo : (466 : ℝ) * 8.314 ≤ rhocCO2 * R := by nlinarith
  have hρR_hi : rhocCO2 * R ≤ (469 : ℝ) * 8.315 := by nlinarith
  have hD_lo : (466 : ℝ) * 8.314 * 304.10 ≤ rhocCO2 * R * TcCO2 := by nlinarith
  have hD_hi : rhocCO2 * R * TcCO2 ≤ (469 : ℝ) * 8.315 * 304.16 := by nlinarith
  have hD : 0 < rhocCO2 * R * TcCO2 := by linarith
  unfold Zc_CO2 M_CO2
  constructor
  · rw [lt_div_iff₀ hD]
    nlinarith
  · rw [div_lt_iff₀ hD]
    nlinarith

/-- The van der Waals prediction Z_c = 3/8 is excluded by the measured CO₂ critical point. -/
theorem vdW_Zc_outside_error_bar (Rg a b : ℝ) (hR : Rg ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    Zc_CO2 < pc a b * vc b / (Rg * Tc Rg a b) := by
  rw [Zc_vdW Rg a b hR ha hb]
  have := Zc_CO2_bounds.2
  linarith

end

end WikiPhysics.CriticalPointThermo
