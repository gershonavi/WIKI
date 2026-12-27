import WikiPhysics.Basic

/-!
# Rotating reference frame (מערכת ייחוס מסתובבת)

**Experimental axiom:** F. Reich, Freiberg 1831: 106 bodies falling 158.5 m landed on average
`28.4 mm` to the east. The bar `± 4 mm` is **ours**: the literature quotes ±0.4 mm but notes that this is
probably ten times too small, and we use the tenfold value.
* `reich_within_error_bar`: the Coriolis prediction `ω cos φ √(8h³/g)/3` lies in the bar
  (`cos 50.92° = 0.6304` is entered as a number);
* `naive_outside_error_bar`: the naive speed-difference estimate, 3/2 as large, does not;
* `rotation_detected`: the measured deflection is positive, so a non-rotating Earth is excluded.

Exact checks:
* `static_point`: the rotating coordinates `x cos ωt + y sin ωt`, `−x sin ωt + y cos ωt` of a fixed point have
  derivatives `ω y'` and `−ω x'`;
* `fixed_star`: for such a point the centrifugal term `ω² r` and the Coriolis term `−2ω² r` add to
  `−ω² r`, the acceleration of circular motion;
* `fall_integral`: `a = 2ω g cos φ · t` integrates to `ω g cos φ t³/3`;
* `equator_centrifugal`, `geostationary`, `liquid_mirror`, `ninety_degree_pulse`, `light_radius`: worked numbers.

Not checked: the vector transport theorem in general and the figure.
-/

namespace WikiPhysics.RotatingFrame

open WikiPhysics

noncomputable section

def omegaE : ℝ := 7.2921e-5

axiom reich : ℝ
axiom reich_measured : (pm 0.0284 0.004).mem reich

/-- predicted deflection in metres -/
def deflection : ℝ := omegaE * 0.6304 * Real.sqrt (8 * 158.5 ^ 3 / 9.81) / 3

lemma root_bounds : (1801 : ℝ) < Real.sqrt (8 * 158.5 ^ 3 / 9.81) ∧
    Real.sqrt (8 * 158.5 ^ 3 / 9.81) < (1803 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem deflection_value : (0.0275 : ℝ) < deflection ∧ deflection < (0.0277 : ℝ) := by
  obtain ⟨a, b⟩ := root_bounds
  unfold deflection omegaE
  constructor <;> linarith

theorem reich_within_error_bar : (pm 0.0284 0.004).mem deflection := by
  obtain ⟨a, b⟩ := deflection_value
  constructor
  · show (0.0284 : ℝ) - 0.004 ≤ deflection; linarith
  · show deflection ≤ (0.0284 : ℝ) + 0.004; linarith

theorem naive_outside_error_bar : ¬ (pm 0.0284 0.004).mem (3 / 2 * deflection) := by
  obtain ⟨a, _⟩ := deflection_value
  rintro ⟨_, h2⟩
  have h2' : 3 / 2 * deflection ≤ (0.0284 : ℝ) + 0.004 := h2
  linarith

theorem rotation_detected : 0 < reich := by
  obtain ⟨h1, _⟩ := reich_measured
  have h1' : (0.0284 : ℝ) - 0.004 ≤ reich := h1
  linarith

theorem static_point (x y w t : ℝ) :
    HasDerivAt (fun s => x * Real.cos (w * s) + y * Real.sin (w * s))
      (w * (-x * Real.sin (w * t) + y * Real.cos (w * t))) t ∧
    HasDerivAt (fun s => -x * Real.sin (w * s) + y * Real.cos (w * s))
      (-w * (x * Real.cos (w * t) + y * Real.sin (w * t))) t := by
  have h0 : HasDerivAt (fun s : ℝ => w * s) w t := by
    simpa using (hasDerivAt_id' t).const_mul w
  constructor
  · have h := (h0.cos.const_mul x).add (h0.sin.const_mul y)
    convert h using 1
    ring
  · have h := (h0.sin.const_mul (-x)).add (h0.cos.const_mul y)
    convert h using 1
    ring

theorem fixed_star (w r : ℝ) : w ^ 2 * r + -(2 * w * (w * r)) = -(w ^ 2 * r) := by ring

theorem fall_integral (k t : ℝ) :
    HasDerivAt (fun s : ℝ => k * s ^ 3 / 3) (k * t ^ 2) t ∧ HasDerivAt (fun s : ℝ => k * s ^ 2) (2 * k * t) t := by
  constructor
  · have h := ((hasDerivAt_pow 3 t).const_mul k).div_const 3
    convert h using 1
    norm_num
    ring
  · have h := (hasDerivAt_pow 2 t).const_mul k
    convert h using 1
    norm_num
    ring

theorem equator_centrifugal : (0.0339 : ℝ) < omegaE ^ 2 * 6378137 ∧
    omegaE ^ 2 * 6378137 < (0.0340 : ℝ) := by
  unfold omegaE; constructor <;> norm_num

/-- `r³ = GM/ω²` lies between the cubes of 42160 km and 42170 km. -/
theorem geostationary : (4.216e7 : ℝ) ^ 3 < 3.986004e14 / omegaE ^ 2 ∧
    3.986004e14 / omegaE ^ 2 < (4.217e7 : ℝ) ^ 3 := by
  unfold omegaE; constructor <;> norm_num

theorem liquid_mirror : (8.9 : ℝ) < 9.81 * 8.5 ^ 2 / (8 * Real.pi ^ 2) ∧
    9.81 * 8.5 ^ 2 / (8 * Real.pi ^ 2) < (9.0 : ℝ) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have h3 : (9.86 : ℝ) < Real.pi ^ 2 := by nlinarith
  have h4 : Real.pi ^ 2 < (9.88 : ℝ) := by nlinarith
  have hp : (0 : ℝ) < 8 * Real.pi ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; linarith

theorem ninety_degree_pulse : (0.99e-3 : ℝ) < 1 / (4 * 42.577e6 * 5.87e-6) ∧
    1 / (4 * 42.577e6 * 5.87e-6) < (1.01e-3 : ℝ) := by
  constructor <;> norm_num

theorem light_radius : (4.11e12 : ℝ) < c / omegaE ∧ c / omegaE < (4.12e12 : ℝ) := by
  unfold c omegaE; constructor <;> norm_num

end

end WikiPhysics.RotatingFrame
