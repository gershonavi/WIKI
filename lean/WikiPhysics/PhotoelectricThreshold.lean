import WikiPhysics.Basic

/-!
# Photoelectric threshold (הגבול האדום של האפקט הפוטואלקטרי)

What is checked here:
* `hc_eVnm`: `hc/e ∈ (1239.84, 1239.85)` eV·nm from the exact SI constants.
* `red_limits`: `λ₀ = hc/W` with `hc = 1239.84 eV·nm` for the illustrative work functions
  W(Cs) = 2.14 eV, W(Na) = 2.36 eV, W(Zn) = 4.33 eV (typical handbook values, quoted from
  memory; real surfaces differ by a few tenths of an eV): 579.3–579.4, 525.3–525.4 and
  286.3–286.4 nm.
* `sodium_400nm`: a 400 nm photon carries 3.0996 eV, so `K_max = hν − W ∈ (0.739, 0.740)` eV on Na.
* `millikan_slope_example`: the stopping-voltage difference between the mercury lines 365.0
  and 546.07 nm, `(h/e)(ν₁ − ν₂) ∈ (1.126, 1.127)` V.
* `classical_delay`: in the wave picture, collecting 2.36 eV through 10⁻²⁰ m² from
  10⁻² W/m² takes more than 3700 s.
* Experimental axiom: Millikan's 1916 slope `h/e`, from his values h = 6.57 × 10⁻²⁷ erg s and
  e = 4.774 × 10⁻¹⁰ esu, i.e. 4.1258 × 10⁻¹⁵ V s, with a 0.5 % bar (his stated accuracy, quoted
  from memory; the interval is ours): [4.105, 4.146] × 10⁻¹⁵ V s.
  `h_over_e_within_error_bar`: the exact modern `h/e` lies inside it.
* Second axiom: Millikan's h itself, 6.57 × 10⁻³⁴ J s with the same 0.5 % (ours).
  `h_outside_error_bar`: the exact SI value of h lies *outside*. The disagreement came from
  Millikan's low value of e, not from the photoelectric slope.

Not checked: the Fowler theory of the threshold and the contact-potential correction.
-/

namespace WikiPhysics.PhotoelectricThreshold

open WikiPhysics

theorem hc_eVnm : (1239.84e-9 : ℝ) < h * c / e ∧ h * c / e < 1239.85e-9 := by
  simp only [h, c, e]; constructor <;> norm_num

theorem red_limits :
    (579.3 : ℝ) < 1239.84 / 2.14 ∧ (1239.84 : ℝ) / 2.14 < 579.4 ∧
    (525.3 : ℝ) < 1239.84 / 2.36 ∧ (1239.84 : ℝ) / 2.36 < 525.4 ∧
    (286.3 : ℝ) < 1239.84 / 4.33 ∧ (1239.84 : ℝ) / 4.33 < 286.4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

theorem sodium_400nm :
    (0.739 : ℝ) < 1239.84 / 400 - 2.36 ∧ (1239.84 : ℝ) / 400 - 2.36 < 0.740 := by
  constructor <;> norm_num

theorem millikan_slope_example :
    (1.126 : ℝ) < h / e * (c / 365.0e-9 - c / 546.07e-9) ∧
      h / e * (c / 365.0e-9 - c / 546.07e-9) < 1.127 := by
  simp only [h, c, e]; constructor <;> norm_num

theorem classical_delay : (3700 : ℝ) < 2.36 * e / (1e-2 * 1e-20) := by
  simp only [e]; norm_num

/-- Millikan (1916): h/e in V s. -/
noncomputable def millikanSlope : ℝ := 6.57e-34 / (4.774e-10 / (10 * 299792458))

theorem millikanSlope_value : (4.1257e-15 : ℝ) < millikanSlope ∧ millikanSlope < 4.1258e-15 := by
  unfold millikanSlope; constructor <;> norm_num

/-- Our 0.5 % interval around Millikan's slope. -/
def slopeBar : Bar := ⟨4.105e-15, 4.146e-15⟩
axiom slopeMeas : ℝ
axiom slopeMeas_bar : slopeBar.mem slopeMeas

theorem h_over_e_within_error_bar : slopeBar.mem (h / e) := by
  show (4.105e-15 : ℝ) ≤ h / e ∧ h / e ≤ 4.146e-15
  simp only [h, e]; constructor <;> norm_num

/-- Millikan's h (J s) with the same 0.5 % (our interval). -/
def millikanHBar : Bar := pm 6.57e-34 0.033e-34
axiom hMillikan : ℝ
axiom hMillikan_bar : millikanHBar.mem hMillikan

theorem h_outside_error_bar : ¬ millikanHBar.mem h := by
  show ¬ ((6.57e-34 - 0.033e-34 : ℝ) ≤ h ∧ h ≤ 6.57e-34 + 0.033e-34)
  simp only [h]; norm_num

end WikiPhysics.PhotoelectricThreshold
