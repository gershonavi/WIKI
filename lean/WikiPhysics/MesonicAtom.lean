import WikiPhysics.Basic

/-!
# Mesonic (muonic) atoms (אטום מזוני)

Experimental axiom: the proton charge radius from muonic-hydrogen Lamb-shift
spectroscopy (Antognini et al. 2013), `r_p = 0.84087 ± 0.00039 fm`.

This file is **propagation and comparison only**:
* `shift_bounds`: the 2S finite-size shift `5.197·r_p²` lies in `(3.671, 3.679) meV`;
* `old_value_excluded`: the pre-2010 electronic value `0.8775 ± 0.0051 fm`
  (its interval, as an input) does not overlap the muonic interval.

Theory checks:
* `fs_coefficient`: `(1/12)·α⁴·94.964³/197.327² ∈ (5.19e-9, 5.20e-9)` MeV/fm²
  (with `α = 1/137.036`);
* `bohr_radius`: `197.327·137.036/94.964 ∈ (284.6, 284.8)` fm;
* `pb_point`: `(3/4)(1/2)·105.66·(82/137.036)² ∈ (14.1, 14.3)` MeV.
-/

namespace WikiPhysics.MesonicAtom

axiom rp : ℝ
axiom rp_bounds : 0.84048 ≤ rp ∧ rp ≤ 0.84126

theorem shift_bounds : 3.671 < 5.197 * rp ^ 2 ∧ 5.197 * rp ^ 2 < 3.679 := by
  obtain ⟨a, b⟩ := rp_bounds
  constructor <;> nlinarith

theorem old_value_excluded : rp < 0.8775 - 0.0051 := by
  have := rp_bounds; linarith

theorem fs_coefficient :
    (5.19e-9 : ℝ) < 1 / 12 * (1 / 137.036) ^ 4 * 94.964 ^ 3 / 197.327 ^ 2 ∧
    (1 / 12 * (1 / 137.036) ^ 4 * 94.964 ^ 3 / 197.327 ^ 2 : ℝ) < 5.20e-9 := by
  norm_num

theorem bohr_radius : (284.6 : ℝ) < 197.327 * 137.036 / 94.964 ∧ (197.327 * 137.036 / 94.964 : ℝ) < 284.8 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem pb_point :
    (14.1 : ℝ) < 3 / 4 * (1 / 2) * 105.66 * (82 / 137.036) ^ 2 ∧
    (3 / 4 * (1 / 2) * 105.66 * (82 / 137.036) ^ 2 : ℝ) < 14.3 := by
  norm_num

end WikiPhysics.MesonicAtom
