import WikiPhysics.Basic

/-!
# Cauchy horizon (אופק קושי)

**No experimental axiom**: Cauchy horizons are a feature of exact solutions of general
relativity; no measurement exists. `GM_sun = 1.32712440018·10²⁰ m³/s²` (IAU) is used only
as an input for the illustrative blueshift time scale.

Exact checks for the Reissner–Nordström metric `f(r) = 1 − 2M/r + Q²/r²` (`G = c = 1`):
* `horizons_are_roots`: `r± = M ± s`, with `s² = M² − Q²`, solve `r² − 2Mr + Q² = 0`;
* `vieta`: `r₊ + r₋ = 2M` and `r₊ r₋ = Q²`;
* `surface_gravity`: with `M = (r₊+r₋)/2`, `Q² = r₊r₋`,
  `f'(r₊)/2 = (M/r₊² − Q²/r₊³) = (r₊ − r₋)/(2r₊²)`, and the same at `r₋` with the sign
  `(r₋ − r₊)/(2r₋²)`;
* example `Q = 0.6 M`: `r₊ = 1.8 M`, `r₋ = 0.2 M`, `κ₋ = 1.6/(2·0.04) = 20/M`;
* `blueshift_time`: for `M = 10 M_sun`, `GM/c³ ∈ (4.925, 4.926)·10⁻⁵ s`, so `1/κ₋` is
  about 2.46 µs.
-/

namespace WikiPhysics.CauchyHorizon

open WikiPhysics

theorem horizons_are_roots (M Q s : ℝ) (hs : s ^ 2 = M ^ 2 - Q ^ 2) :
    (M + s) ^ 2 - 2 * M * (M + s) + Q ^ 2 = 0 ∧ (M - s) ^ 2 - 2 * M * (M - s) + Q ^ 2 = 0 := by
  constructor <;> nlinarith [hs]

theorem vieta (M Q s : ℝ) (hs : s ^ 2 = M ^ 2 - Q ^ 2) :
    (M + s) + (M - s) = 2 * M ∧ (M + s) * (M - s) = Q ^ 2 := by
  constructor
  · ring
  · nlinarith [hs]

theorem surface_gravity (rp rm : ℝ) (hp : rp ≠ 0) :
    (rp + rm) / 2 / rp ^ 2 - rp * rm / rp ^ 3 = (rp - rm) / (2 * rp ^ 2) := by
  field_simp
  ring

theorem surface_gravity_inner (rp rm : ℝ) (hm : rm ≠ 0) :
    (rp + rm) / 2 / rm ^ 2 - rp * rm / rm ^ 3 = (rm - rp) / (2 * rm ^ 2) := by
  field_simp
  ring

theorem example_q06 :
    (1:ℝ) + Real.sqrt (1 - 0.6 ^ 2) = 1.8 ∧ (1:ℝ) - Real.sqrt (1 - 0.6 ^ 2) = 0.2 ∧
      ((1.8:ℝ) - 0.2) / (2 * 0.2 ^ 2) = 20 := by
  have h : Real.sqrt (1 - (0.6:ℝ) ^ 2) = 0.8 := by
    rw [show (1:ℝ) - 0.6 ^ 2 = 0.8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem blueshift_time :
    (4.925e-5:ℝ) < 10 * 1.32712440018e20 / c ^ 3 ∧ 10 * 1.32712440018e20 / c ^ 3 < (4.926e-5:ℝ) := by
  simp only [c]
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

end WikiPhysics.CauchyHorizon
