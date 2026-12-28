import WikiPhysics.Basic

/-!
# Rydberg atom (אטום רידברג)

**Experimental axiom:** the transition between the circular states n = 50 and n = 51 of rubidium, used in the cavity
experiments of the Haroche group, is quoted as 51.1 GHz. The bar `± 0.05 GHz` is **ours** and only expresses the rounding.
* `transition_within_error_bar`: Bohr's formula `cR_∞ (1/50² − 1/51²)` gives 51.099 GHz, inside the bar;
* `orbital_frequency_outside`: the classical orbital frequency `2cR/n³` at n = 50, 52.64 GHz, is outside: close, not equal;
* `correspondence`: it lies between the two neighbouring transition frequencies.
The reduced-mass and quantum-defect corrections (below the bar for circular states) are omitted.

Also: radius and binding energy at n = 50 and n = 137, `saddle` (minimum of `k/r + F r`) and the ionizing field
51 V/cm, lifetime of the circular state (about 29 ms) from the semiclassical rate, quantum defect of rubidium,
blockade radius, and the radio line H109α near 5.009 GHz.
Inputs: quantum defect 3.131 and `C₆/h ≈ 860 GHz µm⁶` for 70S are quoted, approximate literature values.
Not checked: the scaling laws `n⁷`, `n¹¹` and the figure.
-/

namespace WikiPhysics.RydbergAtomBasics

open WikiPhysics

noncomputable section

axiom f50 : ℝ
/-- GHz; our rounding bar -/
axiom f50_measured : (pm 51.1 0.05).mem f50

/-- `c R_∞` in GHz -/
def cR : ℝ := 3.28984196e6
def line (n m : ℝ) : ℝ := cR * (1 / n ^ 2 - 1 / m ^ 2)

theorem transition_within_error_bar : (pm 51.1 0.05).mem (line 50 51) := by
  constructor
  · show (51.1 : ℝ) - 0.05 ≤ line 50 51
    unfold line cR; norm_num
  · show line 50 51 ≤ (51.1 : ℝ) + 0.05
    unfold line cR; norm_num

theorem orbital_frequency_outside : f50 < 2 * cR / 50 ^ 3 := by
  have h : f50 ≤ (51.1 : ℝ) + 0.05 := f50_measured.2
  have : (52.6 : ℝ) < 2 * cR / 50 ^ 3 := by unfold cR; norm_num
  linarith

theorem correspondence : line 50 51 < 2 * cR / 50 ^ 3 ∧ 2 * cR / 50 ^ 3 < line 49 50 := by
  unfold line cR; constructor <;> norm_num

/-- H109α with the reduced-mass factor of hydrogen, GHz -/
theorem h109 : (5.008 : ℝ) < cR * (1 - 1 / 1837.15) * (1 / 109 ^ 2 - 1 / 110 ^ 2) ∧
    cR * (1 - 1 / 1837.15) * (1 / 109 ^ 2 - 1 / 110 ^ 2) < (5.010 : ℝ) := by
  unfold cR; constructor <;> norm_num

theorem sizes : (132 : ℝ) < 0.0529177 * 50 ^ 2 ∧ 0.0529177 * 50 ^ 2 < (133 : ℝ) ∧
    (993 : ℝ) < 0.0529177 * 137 ^ 2 ∧ 0.0529177 * 137 ^ 2 < (994 : ℝ) ∧
    (5.44 : ℝ) < 13605.7 / 50 ^ 2 ∧ 13605.7 / 50 ^ 2 < (5.45 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- atomic units: with `r₀² F = 1` the potential `−1/r − F r` is highest at `r₀`, where it equals `−2/r₀` -/
theorem saddle (F r r0 : ℝ) (hr : 0 < r) (h0 : 0 < r0) (h : r0 ^ 2 * F = 1) :
    -1 / r - F * r ≤ -2 / r0 ∧ -1 / r0 - F * r0 = -2 / r0 := by
  have hF : F = 1 / r0 ^ 2 := by field_simp; linarith
  subst hF
  constructor
  · have e : -2 / r0 - (-1 / r - 1 / r0 ^ 2 * r) = (r - r0) ^ 2 / (r * r0 ^ 2) := by
      field_simp; ring
    have : 0 ≤ (r - r0) ^ 2 / (r * r0 ^ 2) := by positivity
    linarith
  · field_simp; ring

/-- `1/(2n²) = 2/r₀` gives `r₀ = 4n²` and `F = 1/(16 n⁴)`; in V/cm for n = 50 -/
theorem ionizing_field (n : ℝ) (hn : n ≠ 0) : (4 * n ^ 2) ^ 2 * (1 / (16 * n ^ 4)) = 1 ∧
    2 / (4 * n ^ 2) = 1 / (2 * n ^ 2) := by
  constructor <;> field_simp <;> ring

theorem ionizing_value : (51 : ℝ) < 5.14220675e9 / (16 * 50 ^ 4) ∧ 5.14220675e9 / (16 * 50 ^ 4) < (52 : ℝ) := by
  constructor <;> norm_num

/-- `Γ = (2/3) α⁵ (mc²/ħ) / n⁵`; lifetime in ms -/
theorem circular_lifetime :
    (29 : ℝ) < 1000 / (2 / 3 * (1 / 137.036) ^ 5 * 7.7634e20 / 50 ^ 5) ∧
    1000 / (2 / 3 * (1 / 137.036) ^ 5 * 7.7634e20 / 50 ^ 5) < (29.4 : ℝ) := by
  constructor <;> norm_num

theorem rubidium_defect : (6.19 : ℝ) < 13605.7 / (50 - 3.131) ^ 2 ∧ 13605.7 / (50 - 3.131) ^ 2 < (6.20 : ℝ) := by
  constructor <;> norm_num

theorem blockade_radius (R : ℝ) (hR : 0 < R) (h : R ^ 6 = 8.6e5) : (9.7 : ℝ) < R ∧ R < (9.8 : ℝ) := by
  constructor
  · by_contra hc
    push_neg at hc
    have := pow_le_pow_left₀ hR.le hc 6
    rw [h] at this; norm_num at this
  · by_contra hc
    push_neg at hc
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9.8) hc 6
    rw [h] at this; norm_num at this

end

end WikiPhysics.RydbergAtomBasics
