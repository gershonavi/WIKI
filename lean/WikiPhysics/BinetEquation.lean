import WikiPhysics.Basic

/-!
# The Binet equation (משוואת בינה)

`F(1/u) = −m h² u² (u'' + u)` for `u(θ) = 1/r`.

* `ellipse_first`, `ellipse_second`: derivatives of `u = (1 + e cos θ)/p`; `ellipse_equation`: `u'' + u = 1/p`;
  `ellipse_force`: hence the force is `−(m h²/p)/r²`;
* `circle_identity`: for the circle through the centre, `(1 + sin²)/(2a cos³) + u = 8 a² u³` (the second derivative is an input);
* `spiral`: `u = exp(−kθ)` gives `u'' + u = (1 + k²) u`;
* `resonance_first`, `resonance_second`: `v = (B/2) θ sin θ` solves `v'' + v = B cos θ`;
* `energy`: `e² = 1 + 2 ε h²/K²`; `light_particular`, `light_sun`: the bending of light;
* `satellite`: the worked example.

Observation (axiom): the excess advance of Mercury's perihelion, 42.56 ± 0.94 arcsec per century
(Clemence, as quoted in arXiv:2402.04643, table 2). `mercury_within_error_bar`: `6πGM/(c²p)` per orbit gives a value in the bar.

Not checked: the derivation of the relativistic orbit equation and the first-order step from the resonance to the advance.
-/

namespace WikiPhysics.BinetEquation

noncomputable section

open Real

theorem ellipse_first (p e t : ℝ) :
    HasDerivAt (fun t => (1 + e * cos t) / p) (-(e * sin t) / p) t := by
  have h := (((hasDerivAt_cos t).const_mul e).const_add 1).div_const p
  convert h using 1
  ring

theorem ellipse_second (p e t : ℝ) :
    HasDerivAt (fun t => -(e * sin t) / p) (-(e * cos t) / p) t := by
  have h := (((hasDerivAt_sin t).const_mul e).neg).div_const p
  convert h using 1

theorem ellipse_equation (p e t : ℝ) : -(e * cos t) / p + (1 + e * cos t) / p = 1 / p := by ring

theorem ellipse_force (m h p e t : ℝ) :
    -m * h ^ 2 * ((1 + e * cos t) / p) ^ 2 * (-(e * cos t) / p + (1 + e * cos t) / p)
      = -(m * h ^ 2 / p) * ((1 + e * cos t) / p) ^ 2 := by ring

theorem circle_identity (a t : ℝ) (ha : a ≠ 0) (hc : cos t ≠ 0) :
    (1 + sin t ^ 2) / (2 * a * cos t ^ 3) + 1 / (2 * a * cos t) = 8 * a ^ 2 * (1 / (2 * a * cos t)) ^ 3 := by
  have h : sin t ^ 2 = 1 - cos t ^ 2 := by
    have := sin_sq_add_cos_sq t
    linarith
  rw [h]
  field_simp
  ring

theorem spiral (k t : ℝ) : k ^ 2 * exp (-k * t) + exp (-k * t) = (1 + k ^ 2) * exp (-k * t) := by ring

theorem resonance_first (B t : ℝ) :
    HasDerivAt (fun t => B / 2 * (t * sin t)) (B / 2 * (sin t + t * cos t)) t := by
  have h := ((hasDerivAt_id t).mul (hasDerivAt_sin t)).const_mul (B / 2)
  convert h using 1
  simp

theorem resonance_second (B t : ℝ) :
    HasDerivAt (fun t => B / 2 * (sin t + t * cos t)) (B * cos t - B / 2 * (t * sin t)) t := by
  have h := ((hasDerivAt_sin t).add ((hasDerivAt_id t).mul (hasDerivAt_cos t))).const_mul (B / 2)
  convert h using 1
  simp
  ring

theorem resonance_equation (B t : ℝ) :
    (B * cos t - B / 2 * (t * sin t)) + B / 2 * (t * sin t) = B * cos t := by ring

/-- speed: `ṙ = −h u'`, `r θ̇ = h u`; energy of the conic with `1/p = K/h²` -/
theorem energy (K h e s c : ℝ) (hh : h ≠ 0) (hK : K ≠ 0) (hs : s ^ 2 + c ^ 2 = 1) :
    1 + 2 * (h ^ 2 / 2 * ((-(e * s) * (K / h ^ 2)) ^ 2 + ((1 + e * c) * (K / h ^ 2)) ^ 2)
      - K * ((1 + e * c) * (K / h ^ 2))) * h ^ 2 / K ^ 2 = e ^ 2 := by
  have h1 : s ^ 2 = 1 - c ^ 2 := by linarith
  field_simp
  ring_nf
  rw [h1]
  ring

/-- light: a particular solution of `w'' + w = (3μ/b²) cos² θ`; `w''` is written out, `C = cos θ`, `cos 2θ = 2C² − 1` -/
theorem light_particular (μ b C : ℝ) :
    3 * μ / (2 * b ^ 2) * (4 / 3 * (2 * C ^ 2 - 1)) + 3 * μ / (2 * b ^ 2) * (1 - 1 / 3 * (2 * C ^ 2 - 1))
      = 3 * μ / b ^ 2 * C ^ 2 := by ring

theorem light_sun : (1.74 : ℝ) < 4 * 1.476625 / 696000 * 206265 ∧ (4 * 1.476625 / 696000 * 206265 : ℝ) < 1.76 := by
  constructor <;> norm_num

/-- stability exponent: with `g = C u^(−n−2)` and `g(u₀) = u₀`, `1 − g'(u₀) = n + 3`; here `g' = −(n+2) g/u` -/
theorem stability (n u g : ℝ) (hu : u ≠ 0) (h : g = u) : 1 - (-(n + 2) * g / u) = n + 3 := by
  rw [h, mul_div_assoc, div_self hu]; ring

/-- the satellite, km and s: apocentre between 12146 and 12148 km -/
theorem satellite : (12146 : ℝ) < 1 / (2 * (398600 / (7000 * 8.5) ^ 2) - 1 / 7000) ∧
    (1 / (2 * (398600 / (7000 * 8.5) ^ 2) - 1 / 7000) : ℝ) < 12148 := by
  constructor <;> norm_num

/-! ## Mercury -/

/-- GM/c² of the Sun, km -/
def mSun : ℝ := 1.476625
/-- semi-latus rectum, km -/
def pM : ℝ := 57.909e6 * (1 - 0.20563 ^ 2)
/-- orbits in 36525 days -/
def orbits : ℝ := 36525 / 87.969

/-- advance in arcseconds per century: radians `6π m/p` times `180·3600/π` -/
def advance : ℝ := 6 * π * mSun / pM * orbits * (648000 / π)

theorem advance_eq : advance = 6 * mSun / pM * orbits * 648000 := by
  unfold advance
  have : 6 * π * mSun / pM * orbits * (648000 / π) = 6 * mSun / pM * orbits * 648000 * (π / π) := by ring
  rw [this, div_self Real.pi_ne_zero, mul_one]

axiom excess : ℝ
axiom excess_bar : (pm 42.56 0.94).mem excess

theorem mercury_within_error_bar : (pm 42.56 0.94).mem advance := by
  rw [advance_eq]
  unfold mSun pM orbits
  constructor
  · show (42.56 : ℝ) - 0.94 ≤ _
    norm_num
  · show _ ≤ (42.56 : ℝ) + 0.94
    norm_num

end

end WikiPhysics.BinetEquation
