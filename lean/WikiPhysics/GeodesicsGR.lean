import WikiPhysics.Basic

/-!
# Geodesics in general relativity

Checks for the Hebrew article "גאודזות בתורת היחסות הכללית":

* from the proper-time geodesic equation to the coordinate-time form (chain rule algebra);
* the Newtonian limit: with `g₀₀ = −(1 + 2Φ)`, `Γⁿ₀₀ = ∂ₙΦ`, so `ẍ = −∇Φ`; the ISS falls
  with ≈ 8.6 m/s²;
* in Minkowski space the straight (geodesic) worldline has the longest proper time:
  `√(1 − 0.6²) = 0.8`;
* a charged particle keeps `g(u, u) = −1` because `F_{μν} u^μ u^ν = 0` for antisymmetric `F`;
* Schwarzschild: the innermost stable circular orbit is at `r = 6M` with `L² = 12 M²`
  (`V' = V'' = 0`); the photon sphere at `r = 3M`, critical impact parameter `b² = 27 M²`;
* Mercury: the geodesic perihelion advance `6πGM/(c²a(1 − e²))` per orbit amounts to
  42.9″–43.1″ per century, inside the measured anomaly 43.11″ ± 0.45″ (Clemence 1947,
  axiom with error bar);
* light deflection at the Sun's limb `4GM/(c²R☉)` is 1.751″–1.752″; inside the 1919 Príncipe
  result 1.61″ ± 0.30″ and outside the Sobral 4-inch result 1.98″ ± 0.12″ (historical axioms).
-/

namespace WikiPhysics.GeodesicsGR

open WikiPhysics

/-! ## Coordinate time as parameter -/

/-- With `t = x⁰` as parameter: `x'' = x_tt t'² + x_t t''`. If `x_tt t'² + x_t t'' = −G t'²`
and (the `λ = 0` component) `t'' = −G₀ t'²`, then `x_tt = −G + G₀ x_t`. -/
theorem coordinate_time_form (xtt xt tp tpp G G0 : ℝ) (htp : tp ≠ 0)
    (h : xtt * tp ^ 2 + xt * tpp = -G * tp ^ 2) (h0 : tpp = -G0 * tp ^ 2) :
    xtt = -G + G0 * xt := by
  have hsq : tp ^ 2 ≠ 0 := pow_ne_zero 2 htp
  rw [h0] at h
  apply mul_right_cancel₀ hsq
  linear_combination h

/-! ## Newtonian limit -/

/-- `Γⁿ₀₀ = −½ gⁿⁿ ∂ₙ g₀₀` with `gⁿⁿ = 1`, `∂ₙ g₀₀ = −2 ∂ₙΦ`: `Γⁿ₀₀ = ∂ₙΦ`. -/
theorem newtonian_christoffel (dPhi : ℝ) : -(1 / 2) * 1 * (-(2 * dPhi)) = dPhi := by ring

/-- The ISS (420 km up, GM⊕ = 3.986004418 × 10¹⁴ m³/s², R⊕ = 6371 km) falls with 8.6–8.7 m/s². -/
theorem iss_acceleration : 8.6 < (3.986004418e14 : ℝ) / (6.791e6) ^ 2 ∧
    (3.986004418e14 : ℝ) / (6.791e6) ^ 2 < 8.7 := by norm_num

/-! ## Longest proper time -/

theorem twin_factor : Real.sqrt (1 - 0.6 ^ 2) = (0.8 : ℝ) := by
  have : (1 - 0.6 ^ 2 : ℝ) = 0.8 ^ 2 := by norm_num
  rw [this, Real.sqrt_sq (by norm_num)]

/-- For `0 ≤ v < 1` any moving segment has `√(1 − v²) ≤ 1`, with equality only at `v = 0`. -/
theorem moving_clock_slower (v : ℝ) (hv : 0 < v) (hv1 : v < 1) : Real.sqrt (1 - v ^ 2) < 1 := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)

/-! ## Charged particles -/

/-- `F_{μν} u^μ u^ν = 0` for antisymmetric `F`: the Lorentz force is orthogonal to `u`, so the
normalisation `g(u, u) = −1` is preserved. -/
theorem antisymmetric_quadratic {n : ℕ} (F : Fin n → Fin n → ℝ) (hF : ∀ i j, F i j = -F j i)
    (v : Fin n → ℝ) : (∑ i, ∑ j, v i * F i j * v j) = 0 := by
  have h : (∑ i, ∑ j, v i * F i j * v j) = -(∑ i, ∑ j, v i * F i j * v j) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hF j i]
    ring
  linarith

/-! ## Schwarzschild orbits (units G = c = M = 1) -/

/-- `V = 1 − 2/r + L²/r² − 2L²/r³`: `V'(6) = 0` and `V''(6) = 0` when `L² = 12`. -/
theorem isco : (2 : ℝ) / 6 ^ 2 - 2 * 12 / 6 ^ 3 + 6 * 12 / 6 ^ 4 = 0 ∧
    (-4 : ℝ) / 6 ^ 3 + 6 * 12 / 6 ^ 4 - 24 * 12 / 6 ^ 5 = 0 := by norm_num

/-- Photon sphere: `d/dr (1/r² − 2/r³) = −2/r³ + 6/r⁴ = 0` at `r = 3`; `b² = r³/(r − 2) = 27`. -/
theorem photon_sphere : (-2 : ℝ) / 3 ^ 3 + 6 / 3 ^ 4 = 0 ∧ (3 : ℝ) ^ 3 / (3 - 2) = 27 := by norm_num

/-! ## Mercury -/

/-- Heliocentric gravitational constant, m³/s² (DE405). -/
def GMsun : ℝ := 1.32712440018e20
/-- Mercury's semi-major axis (m), eccentricity and period (days). -/
def aMerc : ℝ := 5.7909050e10
def eMerc : ℝ := 0.205630
def TMerc : ℝ := 87.969

/-- Perihelion advance in arcseconds per Julian century: `6πK` rad per orbit, `K = GM/(c²a(1−e²))`,
times `36525/T` orbits, times `648000/π` arcsec per rad (the π cancels). -/
noncomputable def mercury_arcsec : ℝ :=
  6 * (GMsun / (c ^ 2 * aMerc * (1 - eMerc ^ 2))) * (36525 / TMerc) * 648000

theorem mercury_prediction : 42.9 < mercury_arcsec ∧ mercury_arcsec < 43.1 := by
  unfold mercury_arcsec GMsun aMerc eMerc TMerc c; norm_num

/-- Measured anomalous perihelion advance of Mercury, arcsec per century. -/
axiom mercury_anomaly : ℝ
/-- Clemence (1947): 43.11 ± 0.45. -/
axiom mercury_anomaly_bar : (pm 43.11 0.45).mem mercury_anomaly

theorem mercury_within_error_bar : (pm 43.11 0.45).mem mercury_arcsec := by
  obtain ⟨h1, h2⟩ := mercury_prediction
  constructor <;> norm_num <;> linarith

/-! ## Light deflection -/

/-- Nominal solar radius, m (IAU 2015). -/
def Rsun : ℝ := 6.957e8

/-- Deflection at the limb, arcsec. -/
noncomputable def deflection_arcsec : ℝ := 4 * GMsun / (c ^ 2 * Rsun) * 648000 / Real.pi

theorem deflection_prediction : 1.751 < deflection_arcsec ∧ deflection_arcsec < 1.752 := by
  have hp1 := Real.pi_gt_d4
  have hp2 := Real.pi_lt_d4
  have hpos := Real.pi_pos
  unfold deflection_arcsec
  constructor
  · rw [lt_div_iff₀ hpos]
    calc (1.751 : ℝ) * Real.pi < 1.751 * 3.1416 := by linarith
      _ < 4 * GMsun / (c ^ 2 * Rsun) * 648000 := by unfold GMsun c Rsun; norm_num
  · rw [div_lt_iff₀ hpos]
    calc 4 * GMsun / (c ^ 2 * Rsun) * 648000 < 1.752 * 3.1415 := by unfold GMsun c Rsun; norm_num
      _ < 1.752 * Real.pi := by linarith

/-- Dyson, Eddington & Davidson (1920), Príncipe plates: 1.61″ ± 0.30″. -/
theorem principe_within_error_bar : (pm 1.61 0.30).mem deflection_arcsec := by
  obtain ⟨h1, h2⟩ := deflection_prediction
  constructor <;> norm_num <;> linarith

/-- Sobral 4-inch lens: 1.98″ ± 0.12″ — the GR value lies below this bar. -/
theorem sobral_outside_error_bar : ¬ (pm 1.98 0.12).mem deflection_arcsec := by
  obtain ⟨h1, h2⟩ := deflection_prediction
  rintro ⟨h3, _⟩
  norm_num at h3
  linarith

end WikiPhysics.GeodesicsGR
