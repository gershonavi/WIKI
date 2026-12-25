import WikiPhysics.Basic

/-!
# Diamond ring effect (טבעת היהלום)

Experimental axiom: the photospheric solar radius measured by Haberreiter,
Schmutz & Kosovichev (2008), `R☉ = 695 658 ± 140 km`. This is **propagation
only**: the article's geometry uses the angular radius derived from it, and
`sun_angular_within` checks that `R☉/AU` (in arcsec) lies in `(958.9″, 959.4″)`.

Geometric checks (no further experiment):
* `crescent_area`: `∫` of `R(w − dφ²/2)` over `|φ| ≤ φ₀` with `φ₀² = 2w/d` gives
  `(4/3) R w φ₀` (the polynomial identity `R(2wφ₀ − dφ₀³/3) = (4/3)Rwφ₀`);
* `moon_mean_smaller`: at the mean distance 384 400 km the Moon's angular radius
  (932.3″) is below the Sun's (> 958.9″), so a central eclipse is annular;
* `moon_perigee_larger`: at 363 300 km it is above the perihelion Sun (975.5″ bound);
* `valley_angle`: 5 km at the lunar distance is between 2.6″ and 2.8″.
-/

namespace WikiPhysics.DiamondRing

/-- Arcseconds per radian (rational upper/lower bounds suffice; we use 206264.8). -/
def arcsec : ℝ := 206264.8
def AU : ℝ := 149597870.7

axiom Rsun : ℝ
axiom Rsun_bounds : 695518 ≤ Rsun ∧ Rsun ≤ 695798

theorem sun_angular_within : 958.9 < Rsun / AU * arcsec ∧ Rsun / AU * arcsec < 959.4 := by
  obtain ⟨h1, h2⟩ := Rsun_bounds
  rw [show Rsun / AU * arcsec = Rsun * (206264.8 / 149597870.7) by unfold AU arcsec; ring]
  constructor <;> norm_num <;> linarith

theorem crescent_area (R w d φ₀ : ℝ) (hd : d ≠ 0) (h : φ₀ ^ 2 = 2 * w / d) :
    R * (2 * w * φ₀ - d * φ₀ ^ 3 / 3) = 4 / 3 * R * w * φ₀ := by
  have : d * φ₀ ^ 2 = 2 * w := by rw [h]; field_simp
  have e : d * φ₀ ^ 3 = 2 * w * φ₀ := by
    calc d * φ₀ ^ 3 = (d * φ₀ ^ 2) * φ₀ := by ring
      _ = 2 * w * φ₀ := by rw [this]
  rw [e]; ring

def Rmoon : ℝ := 1737.4

theorem moon_mean_smaller : Rmoon / 384400 * arcsec < 958.9 := by
  unfold Rmoon arcsec; norm_num

theorem moon_perigee_larger : 975.5 < Rmoon / 363300 * arcsec := by
  unfold Rmoon arcsec; norm_num

theorem valley_angle : 2.6 < 5 / 384400 * arcsec ∧ 5 / 384400 * arcsec < 2.8 := by
  unfold arcsec; constructor <;> norm_num

end WikiPhysics.DiamondRing
