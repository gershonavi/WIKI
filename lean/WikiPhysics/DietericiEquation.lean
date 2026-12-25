import WikiPhysics.Basic

/-!
# Dieterici equation (משוואת דיטריצי)

Experimental axiom: the critical compressibility of argon,
`Z_c = p_c V_c / (R T_c) = 0.2895` (from `T_c = 150.687 K`, `p_c = 4.863 MPa`,
`ρ_c = 535.6 kg/m³`), with **our** bar `[0.285, 0.294]`.

Honest outcome: **both** two-parameter equations are outside the bar —
van der Waals (`3/8`) by 30%, Dieterici (`2/e² ≈ 0.2707`) by 6.5% — and
`dieterici_closer` proves Dieterici is more than three times closer.
(The bar charts of other gases in the article's figure use tabulated values.)

Theory checks:
* `critical_first`: at `V = 2b`, `T = a/(4Rb)`: `RTV² = a(V − b)`;
* `critical_second`: and `RTV³ = 2a(V − b)²`;
* `critical_exponent`: `a/(R T_c V_c) = 2`;
* `zc_identity`: `(a/(4b²) e^{-2}) · 2b / (R · a/(4Rb)) = 2 e^{-2}`;
* `zc_bounds`: `2/e² ∈ (0.2706, 0.2708)`.
-/

namespace WikiPhysics.DietericiEquation

axiom ZcAr : ℝ
axiom ZcAr_bounds : 0.285 ≤ ZcAr ∧ ZcAr ≤ 0.294

theorem critical_first (a b R : ℝ) (hb : b ≠ 0) (hR : R ≠ 0) :
    R * (a / (4 * R * b)) * (2 * b) ^ 2 = a * (2 * b - b) := by
  first | (field_simp; ring) | field_simp

theorem critical_second (a b R : ℝ) (hb : b ≠ 0) (hR : R ≠ 0) :
    R * (a / (4 * R * b)) * (2 * b) ^ 3 = 2 * a * (2 * b - b) ^ 2 := by
  first | (field_simp; ring) | field_simp

theorem critical_exponent (a b R : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hR : R ≠ 0) :
    a / (R * (a / (4 * R * b)) * (2 * b)) = 2 := by
  first | (field_simp; ring) | field_simp

theorem zc_identity (a b R E : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hR : R ≠ 0) :
    (a / (4 * b ^ 2) * E) * (2 * b) / (R * (a / (4 * R * b))) = 2 * E := by
  first | (field_simp; ring) | field_simp

theorem e_sq_bounds : 7.3890 < Real.exp 1 ^ 2 ∧ Real.exp 1 ^ 2 < 7.3891 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  constructor <;> nlinarith

theorem zc_bounds : 0.2706 < 2 / Real.exp 1 ^ 2 ∧ 2 / Real.exp 1 ^ 2 < 0.2708 := by
  obtain ⟨h1, h2⟩ := e_sq_bounds
  have hp : 0 < Real.exp 1 ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem vdw_excluded : ZcAr < 3 / 8 - 0.08 := by
  have := ZcAr_bounds; linarith

theorem dieterici_excluded : 2 / Real.exp 1 ^ 2 < ZcAr - 0.014 := by
  have := ZcAr_bounds; have := zc_bounds; linarith

theorem dieterici_closer :
    3 * |2 / Real.exp 1 ^ 2 - ZcAr| < |3 / 8 - ZcAr| := by
  have h := ZcAr_bounds; have z := zc_bounds
  rw [abs_of_neg (by linarith), abs_of_pos (by linarith)]
  linarith

end WikiPhysics.DietericiEquation
