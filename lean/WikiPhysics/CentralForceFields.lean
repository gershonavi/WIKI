import WikiPhysics.Basic

/-!
# Central forces and their fields (כוחות מרכזיים ושדותיהם)

* **Experimental axioms.**
  - The heliocentric gravitational parameter `GM☉ = 1.32712440018 × 10²⁰ m³/s²` with the
    published uncertainty `±9 × 10⁹ m³/s²` (JPL ephemeris value, as quoted in the standard
    tables of astronomical constants).
  - The sidereal orbital period of Mercury, `87.9691 d`. The bar `±0.001 d` is **our** bar
    (a comfortable margin around the tabulated value), not a published uncertainty.
* **Theory.** Kepler's third law for a test body, `T = 2π √(a³ / GM☉)`, with Mercury's
  J2000 mean semi-major axis `a = 0.38709893 au` (an input, not derived) and the exact
  astronomical unit `1 au = 149 597 870 700 m`. `mercury_within_error_bar` proves that the
  predicted period lies inside our bar. Mercury's own mass (`1.7 × 10⁻⁷ M☉`) and planetary
  perturbations are neglected; both are far below the bar.
* **Derivations.**
  - `binet_first`, `binet_second`, `binet_kepler`: the conic `u(θ) = (1 + ε cos θ)/p`
    solves the Binet equation `u'' + u = 1/p` of the inverse-square force (checked with
    `HasDerivAt`).
  - `circular_radius`: the effective potential `L²/(2 m r²) − k/r` is stationary at
    `r₀ = L²/(m k)`.
  - `kepler_potential_deriv`: `−d/dr(−k/r) = −k/r²`, i.e. the attractive inverse-square
    force is minus the gradient of `−k/r`.
  - `vis_viva_perihelion`, `lrl_eccentricity`: the vis-viva law at `r = a(1 − ε)` and the
    relation `ε² = 1 + 2 E L² / (m k²)` (magnitude of the Laplace–Runge–Lenz vector), as
    algebraic identities.
  - `apsidal_kepler`, `apsidal_harmonic`, `bertrand_kepler`, `bertrand_harmonic`: the
    near-circular apsidal angle `π/√(n+3)` equals `π` for `n = −2` and `π/2` for `n = 1`;
    and the two closing conditions of Arnold's form of Bertrand's argument
    (`√(α+2) = α+2` and `√(α+2) = 2` for `V ∝ r^α`) force `α = −1` and `α = 2`.
    The limits of the apsidal angle at `E → 0` and `E → ∞`, which Bertrand's argument
    needs, are **not** proved here.
* **Arithmetic.** Earth's speed ratio `(1+ε)/(1−ε)` for `ε = 0.0167` and its perihelion
  speed `30.28–30.29 km/s` (with `a = 1 au`).
-/

namespace WikiPhysics.CentralForceFields
open WikiPhysics Real

/-- Astronomical unit, m (exact by IAU 2012 definition). -/
noncomputable def au : ℝ := 1.495978707e11

/-- Heliocentric gravitational parameter, m³/s². -/
axiom GMsun : ℝ
/-- Published: `1.32712440018(9) × 10²⁰ m³/s²`. -/
axiom GMsun_bar : (pm 1.32712440018e20 9e9).mem GMsun

/-- Mercury's J2000 mean semi-major axis, m (input). -/
noncomputable def aMerc : ℝ := 0.38709893 * 1.495978707e11

/-- `√(a³/GM)`, s. -/
noncomputable def sMerc : ℝ := Real.sqrt (aMerc ^ 3 / GMsun)

/-- Kepler's third law: predicted sidereal period of Mercury, days. -/
noncomputable def Tpred : ℝ := 2 * π * sMerc / 86400

/-- Measured sidereal period of Mercury, days. -/
axiom Tmeas : ℝ
/-- Our bar: `87.9691 ± 0.001 d`. -/
axiom Tmeas_bar : (pm 87.9691 0.001).mem Tmeas

lemma GMsun_pos : 0 < GMsun := by
  obtain ⟨h1, _⟩ := GMsun_bar
  simp only [pm] at h1
  linarith

theorem sMerc_bounds : (1209665.3 : ℝ) < sMerc ∧ sMerc < 1209665.5 := by
  obtain ⟨h1, h2⟩ := GMsun_bar
  simp only [pm] at h1 h2
  have hG := GMsun_pos
  unfold sMerc aMerc
  constructor
  · rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ hG]
    nlinarith [h2]
  · rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ hG]
    nlinarith [h1]

theorem Tpred_bounds : (87.9693 : ℝ) < Tpred ∧ Tpred < 87.96937 := by
  obtain ⟨s1, s2⟩ := sMerc_bounds
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have lo : (3.141592 : ℝ) * 1209665.3 < π * sMerc :=
    mul_lt_mul'' p1 s1 (by norm_num) (by norm_num)
  have hi : π * sMerc < (3.141593 : ℝ) * 1209665.5 :=
    mul_lt_mul'' p2 s2 (by linarith [Real.pi_pos]) (by linarith)
  unfold Tpred
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

/-- Kepler's third law with the measured `GM☉` reproduces Mercury's period. -/
theorem mercury_within_error_bar : |Tpred - Tmeas| ≤ 0.0015 := by
  obtain ⟨h1, h2⟩ := Tmeas_bar
  obtain ⟨p1, p2⟩ := Tpred_bounds
  simp only [pm] at h1 h2
  rw [abs_le]; constructor <;> linarith

/-! ## Binet equation for the inverse-square force -/

theorem binet_first (p ecc θ : ℝ) :
    HasDerivAt (fun t => (1 + ecc * Real.cos t) / p) (-(ecc * Real.sin θ) / p) θ := by
  have h := (((Real.hasDerivAt_cos θ).const_mul ecc).const_add 1).div_const p
  convert h using 1 <;> first | ring | rfl

theorem binet_second (p ecc θ : ℝ) :
    HasDerivAt (fun t => -(ecc * Real.sin t) / p) (-(ecc * Real.cos θ) / p) θ := by
  have h := (((Real.hasDerivAt_sin θ).const_mul ecc).neg).div_const p
  convert h using 1

/-- `u'' + u = 1/p` for the conic `u = (1 + ε cos θ)/p`. -/
theorem binet_kepler (p ecc θ : ℝ) :
    -(ecc * Real.cos θ) / p + (1 + ecc * Real.cos θ) / p = 1 / p := by
  ring

/-! ## Effective potential, gradient, vis-viva, Laplace–Runge–Lenz -/

/-- `d/dr [L²/(2 m r²) − k/r] = −L²/(m r³) + k/r²` vanishes at `r₀ = L²/(m k)`. -/
theorem circular_radius (m k L : ℝ) (hm : m ≠ 0) (hk : k ≠ 0) (hL : L ≠ 0) :
    -(L ^ 2 / (m * (L ^ 2 / (m * k)) ^ 3)) + k / (L ^ 2 / (m * k)) ^ 2 = 0 := by
  first | (field_simp; ring) | field_simp

/-- The derivative of `V(r) = −k/r` is `k/r²`, so the radial force `−V'(r) = −k/r²`. -/
theorem kepler_potential_deriv (k r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun x => -k / x) (k / r ^ 2) r := by
  have h := (hasDerivAt_inv hr).const_mul (-k)
  convert h using 1 <;> first | ring | (funext x; ring) | rfl

/-- Vis-viva `v² = GM (2/r − 1/a)` at perihelion `r = a(1 − ε)`. -/
theorem vis_viva_perihelion (GM a ecc : ℝ) (ha : a ≠ 0) (he : 1 - ecc ≠ 0) :
    GM * (2 / (a * (1 - ecc)) - 1 / a) = GM * (1 + ecc) / (a * (1 - ecc)) := by
  first | (field_simp; ring) | field_simp

/-- With `E = −k/(2a)` and `L² = m k a (1 − ε²)`: `1 + 2 E L²/(m k²) = ε²`. -/
theorem lrl_eccentricity (m k a ecc : ℝ) (hm : m ≠ 0) (hk : k ≠ 0) (ha : a ≠ 0) :
    1 + 2 * (-k / (2 * a)) * (m * k * a * (1 - ecc ^ 2)) / (m * k ^ 2) = ecc ^ 2 := by
  first | (field_simp; ring) | field_simp

/-! ## Bertrand's theorem: the arithmetic of the apsidal angle -/

/-- Inverse-square force (`n = −2`): apsidal angle `π`, the orbit closes after one turn. -/
theorem apsidal_kepler : π / Real.sqrt ((-2 : ℝ) + 3) = π := by
  norm_num

/-- Linear force (`n = 1`): apsidal angle `π/2`. -/
theorem apsidal_harmonic : π / Real.sqrt ((1 : ℝ) + 3) = π / 2 := by
  have : Real.sqrt ((1 : ℝ) + 3) = 2 := by
    rw [show (1 : ℝ) + 3 = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [this]

/-- Attractive `V ∝ r^α`, `α < 0`: matching the near-circular angle `π/√(α+2)` with the
`E → 0` limit `π/(α+2)` forces `α = −1`. -/
theorem bertrand_kepler (α : ℝ) (h : 0 < α + 2) (h2 : Real.sqrt (α + 2) = α + 2) :
    α = -1 := by
  have h3 := Real.sq_sqrt h.le
  rw [h2] at h3
  have h4 : (α + 2) * (α + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp h4 with h5 | h5
  · linarith
  · linarith

/-- `α > 0`: matching `π/√(α+2)` with the `E → ∞` limit `π/2` forces `α = 2`. -/
theorem bertrand_harmonic (α : ℝ) (h : 0 < α + 2) (h2 : Real.sqrt (α + 2) = 2) :
    α = 2 := by
  have h3 := Real.sq_sqrt h.le
  rw [h2] at h3
  linarith

/-! ## Worked example: Earth's orbit, ε = 0.0167 -/

theorem earth_speed_ratio :
    (1.0339 : ℝ) < (1 + 0.0167) / (1 - 0.0167) ∧ (1 + 0.0167) / (1 - 0.0167) < (1.0340 : ℝ) := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

/-- Perihelion speed `√(GM/a · (1+ε)/(1−ε))` with `a = 1 au`: between 30.28 and 30.29 km/s. -/
theorem earth_perihelion_speed :
    (30280 : ℝ) < Real.sqrt (1.32712440018e20 / 1.495978707e11 * ((1 + 0.0167) / (1 - 0.0167))) ∧
    Real.sqrt (1.32712440018e20 / 1.495978707e11 * ((1 + 0.0167) / (1 - 0.0167))) < 30290 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

end WikiPhysics.CentralForceFields
