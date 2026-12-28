import WikiPhysics.Basic

/-!
# First observation of gravitational waves, GW150914 (התצפית הראשונה בגלי כבידה)

**Experimental axioms** (published 90 % intervals)
* radiated energy `5.3 (+0.9/−0.8) × 10⁴⁷ J`;
* arrival-time difference `6.9 (+0.5/−0.4) ms`.

Theory: three solar masses times `c²` lies inside the energy bar; the light travel time between the sites
exceeds the measured delay. The chirp equation is derived from Kepler's law, the orbital energy and the quadrupole
formula (given); the time to merger at 35 Hz, the separation at 75 Hz, and the area theorem are checked numerically.
The masses are used at their central values, so the energy check is a consistency check of the published set.
* `mass_grouping`: (m₁m₂)^3/M is the fifth power of the chirp mass, the cube of m₁m₂/M^{1/3}. `strain_100Hz`: h = 1.76e-21 with (GM/c³)^{5/3} and (πf)^{2/3} bounded through their cubes. `graviton_wavelength`, `graviton_delay`: worked numbers for the published bound 1.2e-22 eV.
-/

namespace WikiPhysics.GW150914Event

open Real

noncomputable section

axiom Erad : ℝ
axiom Erad_bar : (4.5e47 : ℝ) ≤ Erad ∧ Erad ≤ 6.2e47
def Emass : ℝ := (35 + 30 - 62) * 1.98841e30 * c ^ 2
theorem energy_within_error_bar : (4.5e47 : ℝ) ≤ Emass ∧ Emass ≤ 6.2e47 := by
  unfold Emass c; constructor <;> norm_num

axiom delay : ℝ
/-- milliseconds -/
axiom delay_bar : (6.5 : ℝ) ≤ delay ∧ delay ≤ 7.4
theorem light_time : |3002e3 / c * 1000 - 10.01| < 0.01 := by unfold c; rw [abs_lt]; constructor <;> norm_num
theorem delay_allowed : delay < 3002e3 / c * 1000 := by
  have h := delay_bar.2
  have h2 := (abs_lt.mp light_time).1
  linarith

/-! ## Chirp -/

/-- `ṙ` from `E = −G m₁m₂/2r` and the quadrupole luminosity: `(G m₁m₂/2r²) ṙ = −(32/5) G⁴ m₁²m₂² M/(c⁵ r⁵)` -/
theorem shrinking (G m1 m2 M r rd k : ℝ) (hG : G ≠ 0) (h1 : m1 ≠ 0) (h2 : m2 ≠ 0) (hr : r ≠ 0) (hk : k ≠ 0)
    (h : G * m1 * m2 / (2 * r ^ 2) * rd = -(32 / 5) * (G ^ 4 * m1 ^ 2 * m2 ^ 2 * M / (k * r ^ 5))) :
    rd = -(64 / 5) * (G ^ 3 * m1 * m2 * M / (k * r ^ 3)) := by
  have hp : G * m1 * m2 / (2 * r ^ 2) ≠ 0 := by positivity
  apply mul_left_cancel₀ hp
  rw [h]; field_simp; ring
/-- Kepler: `f² r³` constant gives `ḟ/f = −(3/2) ṙ/r` -/
theorem kepler_rate (f r fd rd : ℝ) (hf : f ≠ 0) (hr : r ≠ 0)
    (h : 2 * f * fd * r ^ 3 + f ^ 2 * (3 * r ^ 2 * rd) = 0) : fd / f = -(3 / 2) * (rd / r) := by
  have h2 : f * r ^ 2 * (2 * fd * r + 3 * f * rd) = 0 := by linear_combination h
  have h3 := (mul_eq_zero.mp h2).resolve_left (mul_ne_zero hf (pow_ne_zero 2 hr))
  field_simp
  linarith
/-- chirp mass of 35 and 30: `M^5 = (m₁m₂)³/(m₁+m₂)` -/
theorem chirp_mass (M : ℝ) (hM : 0 < M) (h : M ^ 5 = (35 * 30) ^ 3 / 65) : 28.1 < M ∧ M < 28.3 := by
  constructor
  · exact lt_of_pow_lt_pow_left₀ 5 hM.le (by rw [h]; norm_num)
  · exact lt_of_pow_lt_pow_left₀ 5 (by norm_num) (by rw [h]; norm_num)
/-- time left at 35 Hz, cubed to avoid fractional powers: `t³ x⁵ y⁸ = (5/256)³`, `x = 30.8 GM☉/c³`, `y = πf ≈ 109.96` -/
theorem time_left (t : ℝ) (ht : 0 < t) (h : t ^ 3 * ((1.517e-4) ^ 5 * 109.96 ^ 8) = (5 / 256) ^ 3) :
    0.16 < t ∧ t < 0.17 := by
  have hp : (0 : ℝ) < (1.517e-4) ^ 5 * 109.96 ^ 8 := by positivity
  constructor
  · apply lt_of_pow_lt_pow_left₀ 3 ht.le
    apply lt_of_mul_lt_mul_right _ hp.le
    rw [h]; norm_num
  · apply lt_of_pow_lt_pow_left₀ 3 (by norm_num)
    apply lt_of_mul_lt_mul_right _ hp.le
    rw [h]; norm_num

/-! ## Size -/

/-- separation at the peak: `r³ = GM/ω²`, `M = 71` Suns, `ω = 471.2 /s` -/
theorem separation (r : ℝ) (hr : 0 < r) (h : r ^ 3 = 71 * 1.32712e20 / 471.24 ^ 2) : 348e3 < r ∧ r < 350e3 := by
  constructor
  · exact lt_of_pow_lt_pow_left₀ 3 hr.le (by rw [h]; norm_num)
  · exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) (by rw [h]; norm_num)
theorem horizons : |2 * 71 * 1.32712e20 / c ^ 2 / 1000 - 209.7| < 0.1 := by
  unfold c; rw [abs_lt]; constructor <;> norm_num
theorem arm_change : (1e-21 : ℝ) * 4000 = 4e-18 := by norm_num
theorem chance : (16 : ℝ) / 365 / 203000 < 2.2e-7 := by norm_num

/-- horizon area grows, in units `16π` (solar masses)²: `s = √(1 − 0.68²)` -/
theorem area_theorem : (35 : ℝ) ^ 2 + 30 ^ 2 < 62 ^ 2 * (1 + √(1 - 0.68 ^ 2)) / 2 := by
  have h : (0.7 : ℝ) < √(1 - 0.68 ^ 2) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  nlinarith

/-- with `a = 𝓜`, `b = m₁m₂`, `k³ = M`: `a⁵ = b³/M` means `a⁵ = (b/k)³` -/
theorem mass_grouping (a b k : ℝ) (hk : k ≠ 0) (h : a ^ 5 = b ^ 3 / k ^ 3) : a ^ 5 = (b / k) ^ 3 := by rw [h, div_pow]

/-- `x³ = (GM/c³)⁵`, `y³ = (πf)²` at 100 Hz, distance 440 Mpc in metres -/
theorem strain_100Hz (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (h1 : x ^ 3 = (1.517e-4) ^ 5) (h2 : y ^ 3 = 314.16 ^ 2) :
    (4.31e-7 : ℝ) < x ∧ x < 4.32e-7 ∧ (46 : ℝ) < y ∧ y < 46.5 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hc
    push_neg at hc
    have : x ^ 3 ≤ (4.31e-7 : ℝ) ^ 3 := pow_le_pow_left₀ hx.le hc 3
    rw [h1] at this; norm_num at this
  · by_contra hc
    push_neg at hc
    have : (4.32e-7 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hc 3
    rw [h1] at this; norm_num at this
  · by_contra hc
    push_neg at hc
    have : y ^ 3 ≤ (46 : ℝ) ^ 3 := pow_le_pow_left₀ hy.le hc 3
    rw [h2] at this; norm_num at this
  · by_contra hc
    push_neg at hc
    have : (46.5 : ℝ) ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ (by norm_num) hc 3
    rw [h2] at this; norm_num at this

theorem strain_value : |(4 * 2.998e8 / (440 * 3.0857e22) * 4.315e-7 * 46.2 / 1e-21 : ℝ) - 1.76| < 0.01 := by
  rw [abs_lt]; constructor <;> norm_num

theorem graviton_wavelength : |(1.23984e-6 / 1.2e-22 / 1e16 : ℝ) - 1.033| < 0.001 := by rw [abs_lt]; constructor <;> norm_num

theorem graviton_delay : |(440 * 3.0857e22 * 2.998e8 / (2 * (1.0332e16) ^ 2) * (1 / 35 ^ 2 - 1 / 250 ^ 2) : ℝ) - 0.015| < 0.001 := by
  rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.GW150914Event
