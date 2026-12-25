import WikiPhysics.Basic

/-!
# Birkhoff–Jebsen theorem — the spherical vacuum solution is Schwarzschild

Metric ansatz ds² = −e^{2α(t,r)}dt² + e^{2β(t,r)}dr² + r²dΩ². The Einstein tensor has
G_tr = (2/r)∂_tβ, r²G_rr = 2r∂_rα + 1 − e^{2β} and r²e^{2(β−α)}G_tt = 2r∂_rβ − 1 + e^{2β}.
Vacuum: β = β(r); the sum gives ∂_r(α + β) = 0; and G_tt = 0 is (r(1 − e^{−2β}))′ = 0, so
e^{−2β} = 1 − R_s/r.

* Experimental axiom: the heliocentric gravitational constant GM☉ = 1.32712440018 × 10²⁰ m³/s²
  with bar ± 8 × 10⁹ m³/s²; c is exact. `sun_schwarzschild_radius` propagates it.
* `sum_identity`: with A = ∂_rα, Bp = ∂_rβ, X = e^{2β} (as real numbers),
  (2rBp − 1 + X) + (2rA + 1 − X) = 2r(A + Bp): the G_tt and G_rr equations together give
  ∂_r(α + β) = 0.
* `schwarzschild_solves`: with e^{−2β} = 1 − R_s/r, r(1 − e^{−2β}) = R_s for every r ≠ 0, so the
  G_tt equation holds.
* `sun_schwarzschild_radius`: 2GM☉/c² lies between 2953.2 and 2953.3 m.
* `earth_clock`: GM⊕/(R⊕c²) × 86400 s with GM⊕ = 3.986004418 × 10¹⁴ m³/s² and R⊕ = 6.371 × 10⁶ m is
  between 60.1 and 60.2 μs per day (clock at the surface relative to infinity).
-/

namespace WikiPhysics.BirkhoffGR

def barGMsun : Bar := pm 1.32712440018e20 8e9
axiom GMsun : ℝ
axiom GMsun_measured : barGMsun.mem GMsun

theorem sum_identity (r A Bp X : ℝ) :
    (2 * r * Bp - 1 + X) + (2 * r * A + 1 - X) = 2 * r * (A + Bp) := by ring

theorem schwarzschild_solves (r Rs : ℝ) (hr : r ≠ 0) : r * (1 - (1 - Rs / r)) = Rs := by
  have : 1 - (1 - Rs / r) = Rs / r := by ring
  rw [this, mul_div_cancel₀ Rs hr]

theorem sun_schwarzschild_radius (g : ℝ) (hg : barGMsun.mem g) :
    2953.2 < 2 * g / c ^ 2 ∧ 2 * g / c ^ 2 < 2953.3 := by
  obtain ⟨h1, h2⟩ := hg
  norm_num [barGMsun, pm] at h1 h2
  unfold c
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

theorem earth_clock :
    60.1e-6 < 3.986004418e14 / (6.371e6 * c ^ 2) * 86400 ∧
    3.986004418e14 / (6.371e6 * c ^ 2) * 86400 < 60.2e-6 := by
  unfold c; norm_num

end WikiPhysics.BirkhoffGR
