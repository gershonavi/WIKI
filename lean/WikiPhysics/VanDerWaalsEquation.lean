import WikiPhysics.Basic

/-!
# Van der Waals equation — משוואת ואן דר ואלס

`p(v, T) = R T/(v − b) − a/v²` for one mole.

* **Critical point (exact algebra, all `a, b, R > 0`).** At `v_c = 3b`, `T_c = 8a/(27 R b)`:
  `p = a/(27 b²)` (`critical_pressure`), the first derivative `−RT/(v−b)² + 2a/v³` vanishes
  (`critical_first`) and the second derivative `2RT/(v−b)³ − 6a/v⁴` vanishes
  (`critical_second`); `pv_deriv` proves the first-derivative formula as a `HasDerivAt`.
  `critical_Z`: `p_c v_c/(R T_c) = 3/8`; `constants_from_critical`: `a = 27 R² T_c²/(64 p_c)` and
  `b = R T_c/(8 p_c)`.
* **Law of corresponding states:** `reduced_form`: with `v = 3b·v_r`, `T = T_c·T_r`,
  `p/p_c = 8T_r/(3v_r − 1) − 3/v_r²`.
* **Boyle and inversion temperatures:** `boyle`: `b − a/(R T_B) = 0` for `T_B = a/(R b)`, and
  `T_B = (27/8) T_c`; `inversion`: `2a/(R b) = (27/4) T_c`.
* **Numbers for CO₂** (inputs `T_c = 304.13 K`, `p_c = 7.3773 MPa`): `a ∈ (0.3656, 0.3657)`,
  `b ∈ (4.284, 4.285) × 10⁻⁵`; with `a = 0.3657`, `b = 4.285 × 10⁻⁵` the pressure of 1 mol in
  1 L at 300 K is in `(2.240, 2.241) MPa`, against the ideal `R·300/10⁻³ ∈ (2.4943, 2.4944) MPa`;
  the free-expansion cooling `(a/c_v)(1/v₁ − 1/v₂)` with `c_v = 28.9` is in `(6.32, 6.33) K`;
  the reduced Maxwell pressures at `T_r = 0.9`: `p(0.6034) , p(2.3488) ∈ (0.646, 0.648)`.
* **Measured value (axiom; the bar is ours).** The critical compressibility factor of CO₂,
  `Z_c = p_c v_c/(R T_c) ≈ 0.2745` (from `p_c`, `T_c` and `v_c ≈ 94.1 cm³/mol`), as the axiom
  `Z_c ∈ [0.270, 0.280]`. `vdw_Zc_outside_error_bar` proves that the van der Waals value 3/8
  lies outside it: the equation does not describe the critical region quantitatively.
* **Not checked:** the equal-area condition itself (it needs a logarithm; solved numerically),
  the statistical-mechanics derivation, `c_p − c_v`, and the critical constants of CO₂
  (quoted from memory as standard values).
-/

namespace WikiPhysics.VanDerWaalsEquation
open WikiPhysics

noncomputable section

def p (R a b v T : ℝ) : ℝ := R * T / (v - b) - a / v ^ 2
def vc (b : ℝ) : ℝ := 3 * b
def Tc (R a b : ℝ) : ℝ := 8 * a / (27 * R * b)
def pc (a b : ℝ) : ℝ := a / (27 * b ^ 2)

variable {R a b : ℝ}

theorem critical_pressure (hR : 0 < R) (ha : 0 < a) (hb : 0 < b) :
    p R a b (vc b) (Tc R a b) = pc a b := by
  unfold p vc Tc pc
  have : (3 * b - b) = 2 * b := by ring
  rw [this]
  first | (field_simp; ring) | field_simp

theorem critical_first (hR : 0 < R) (ha : 0 < a) (hb : 0 < b) :
    -(R * Tc R a b) / (vc b - b) ^ 2 + 2 * a / (vc b) ^ 3 = 0 := by
  unfold vc Tc
  have : (3 * b - b) = 2 * b := by ring
  rw [this]
  first | (field_simp; ring) | field_simp

theorem critical_second (hR : 0 < R) (ha : 0 < a) (hb : 0 < b) :
    2 * (R * Tc R a b) / (vc b - b) ^ 3 - 6 * a / (vc b) ^ 4 = 0 := by
  unfold vc Tc
  have : (3 * b - b) = 2 * b := by ring
  rw [this]
  first | (field_simp; ring) | field_simp

theorem pv_deriv (T v : ℝ) (hv : v ≠ 0) (hvb : v - b ≠ 0) :
    HasDerivAt (fun v => R * T / (v - b) - a / v ^ 2)
      (-(R * T) / (v - b) ^ 2 + 2 * a / v ^ 3) v := by
  have h1 : HasDerivAt (fun v => v - b) 1 v := (hasDerivAt_id v).sub_const b
  have h2 := (h1.inv hvb).const_mul (R * T)
  have h3 : HasDerivAt (fun v => v ^ 2) (2 * v) v := by
    simpa using (hasDerivAt_pow 2 v)
  have h4 := (h3.inv (pow_ne_zero 2 hv)).const_mul a
  have h5 := h2.sub h4
  convert h5 using 1
  first | (field_simp; ring) | field_simp

theorem critical_Z (hR : 0 < R) (ha : 0 < a) (hb : 0 < b) :
    pc a b * vc b / (R * Tc R a b) = 3 / 8 := by
  unfold pc vc Tc
  first | (field_simp; ring) | field_simp

theorem constants_from_critical (hR : 0 < R) (ha : 0 < a) (hb : 0 < b) :
    27 * R ^ 2 * (Tc R a b) ^ 2 / (64 * pc a b) = a ∧ R * Tc R a b / (8 * pc a b) = b := by
  unfold Tc pc
  constructor <;> first | (field_simp; ring) | field_simp

theorem reduced_form (hR : 0 < R) (ha : 0 < a) (hb : 0 < b) (vr Tr : ℝ) (hvr : vr ≠ 0)
    (h3 : 3 * vr - 1 ≠ 0) :
    p R a b (3 * b * vr) (Tc R a b * Tr) / pc a b = 8 * Tr / (3 * vr - 1) - 3 / vr ^ 2 := by
  unfold p Tc pc
  have e : 3 * b * vr - b = b * (3 * vr - 1) := by ring
  rw [e]
  first | (field_simp; ring) | field_simp

theorem boyle (hR : 0 < R) (ha : 0 < a) (hb : 0 < b) :
    b - a / (R * (a / (R * b))) = 0 ∧ a / (R * b) = 27 / 8 * Tc R a b := by
  unfold Tc
  constructor <;> first | (field_simp; ring) | field_simp

theorem inversion (hR : 0 < R) (ha : 0 < a) (hb : 0 < b) :
    2 * a / (R * b) = 27 / 4 * Tc R a b := by
  unfold Tc; first | (field_simp; ring) | field_simp

/-! ## CO₂ numbers -/

theorem co2_a : (0.3656 : ℝ) < 27 * WikiPhysics.R ^ 2 * 304.13 ^ 2 / (64 * 7.3773e6) ∧
    27 * WikiPhysics.R ^ 2 * 304.13 ^ 2 / (64 * 7.3773e6) < 0.3657 := by
  unfold WikiPhysics.R kB NA; constructor <;> norm_num

theorem co2_b : (4.284e-5 : ℝ) < WikiPhysics.R * 304.13 / (8 * 7.3773e6) ∧
    WikiPhysics.R * 304.13 / (8 * 7.3773e6) < 4.285e-5 := by
  unfold WikiPhysics.R kB NA; constructor <;> norm_num

theorem co2_one_litre :
    (2.240e6 : ℝ) < p WikiPhysics.R 0.3657 4.285e-5 1e-3 300 ∧
    p WikiPhysics.R 0.3657 4.285e-5 1e-3 300 < 2.241e6 := by
  unfold p WikiPhysics.R kB NA; constructor <;> norm_num

theorem ideal_one_litre : (2.4943e6 : ℝ) < WikiPhysics.R * 300 / 1e-3 ∧
    WikiPhysics.R * 300 / 1e-3 < 2.4944e6 := by
  unfold WikiPhysics.R kB NA; constructor <;> norm_num

theorem free_expansion : (6.32 : ℝ) < 0.3657 / 28.9 * (1 / 1e-3 - 1 / 2e-3) ∧
    (0.3657 : ℝ) / 28.9 * (1 / 1e-3 - 1 / 2e-3) < 6.33 := by
  constructor <;> norm_num

def pr (v T : ℝ) : ℝ := 8 * T / (3 * v - 1) - 3 / v ^ 2

theorem maxwell_09 : (0.646 : ℝ) < pr 0.6034 0.9 ∧ pr 0.6034 0.9 < 0.648 ∧
    (0.646 : ℝ) < pr 2.3488 0.9 ∧ pr 2.3488 0.9 < 0.648 := by
  unfold pr; norm_num

/-- Critical compressibility factor of CO₂ (measured). -/
axiom Zc_CO2 : ℝ
/-- ≈ 0.2745 from the standard critical constants; the bar [0.270, 0.280] is ours. -/
axiom Zc_CO2_bar : 0.270 ≤ Zc_CO2 ∧ Zc_CO2 ≤ 0.280

theorem vdw_Zc_outside_error_bar : ¬ ((0.270 : ℝ) ≤ 3 / 8 ∧ (3 / 8 : ℝ) ≤ 0.280) := by
  norm_num

theorem vdw_Zc_ne_measured : (3 / 8 : ℝ) ≠ Zc_CO2 := by
  have := Zc_CO2_bar.2
  intro h; rw [← h] at this; norm_num at this

end

end WikiPhysics.VanDerWaalsEquation
