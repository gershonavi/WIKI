import WikiPhysics.Basic

/-!
# Barycenter — where the Earth–Moon, Pluto–Charon and Sun–Jupiter systems balance

r₁ = a / (1 + m₁/m₂) is the distance of the primary's centre from the barycenter.

* Experimental axiom: the Earth/Moon mass ratio 81.300568 (IERS/IAU value from lunar laser
  ranging and spacecraft tracking), with *our* bar ± 0.000010 (wider than the quoted error).
  The mean Earth–Moon distance 384 399 km and the Earth's mean radius 6371 km are taken as given.
* `earth_moon_barycenter`: for every mass ratio in the bar, 4670 km < r₁ < 4671.5 km, i.e. inside
  the Earth (`inside_earth`).
* `pluto_charon_outside`: with Charon/Pluto = 0.1218, a = 19 596 km, R = 1188.3 km, the barycenter
  lies outside Pluto.
* `sun_jupiter_outside`: with M☉/M_J = 1047.348, a = 778.479 × 10⁶ km, R☉ = 695 700 km,
  r₁/R☉ is between 1.06 and 1.08 (the input masses are taken as given; this is propagation only).
* `jupiter_eccentricity`: with e = 0.0484, 1/(1 − e) < 1.06 < 1.067, so the barycenter stays outside
  the Sun at perihelion and aphelion of Jupiter alike.
-/

namespace WikiPhysics.Barycenter

def aEM : ℝ := 384399
def Rearth : ℝ := 6371

def barQ : Bar := ⟨81.300568 - 0.00001, 81.300568 + 0.00001⟩
axiom qEM : ℝ
axiom qEM_measured : barQ.mem qEM

theorem earth_moon_barycenter (q : ℝ) (hq : barQ.mem q) :
    4670 < aEM / (1 + q) ∧ aEM / (1 + q) < 4671.5 := by
  obtain ⟨h1, h2⟩ := hq
  norm_num [barQ] at h1 h2
  unfold aEM
  constructor
  · rw [lt_div_iff₀ (by linarith)]; nlinarith
  · rw [div_lt_iff₀ (by linarith)]; nlinarith

theorem inside_earth (q : ℝ) (hq : barQ.mem q) : aEM / (1 + q) < Rearth := by
  have := (earth_moon_barycenter q hq).2
  unfold Rearth; linarith

theorem pluto_charon_outside : (1188.3 : ℝ) < 19596 / (1 + 1 / 0.1218) := by norm_num

theorem sun_jupiter_outside : (1.06 : ℝ) < 778.479e6 / (1 + 1047.348) / 695700 ∧
    778.479e6 / (1 + 1047.348) / 695700 < (1.08 : ℝ) := by
  constructor <;> norm_num

theorem jupiter_eccentricity : 1 / (1 - (0.0484 : ℝ)) < 1.06 ∧
    (1.06 : ℝ) < 778.479e6 / (1 + 1047.348) / 695700 := by
  constructor <;> norm_num

end WikiPhysics.Barycenter
