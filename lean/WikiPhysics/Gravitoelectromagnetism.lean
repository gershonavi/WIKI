import WikiPhysics.Basic

/-!
# Gravitoelectromagnetism

Checks for the Hebrew article "גרביטואלקטרומגנטיות":

* Lorenz-gauge potentials: with `E_g = −∇φ` (static) Gauss's law `∇·E_g = −4πGρ` is Poisson's
  equation `∇²φ = 4πGρ` (a sign check of the analogy `1/ε₀ ↔ −4πG`);
* the field of a uniform rotating sphere at its equator: `(G/2c²) · (2/5)mR²ω / R³ = Gmω/(5c²R)
  = 2πR g₀/(5c²T)`; for the Earth (uniform-sphere value) 1.0 × 10⁻¹⁴ s⁻¹;
* Gravity Probe B: the geodetic precession `(3/2) (GM/a²) v/c²` with `v² = GM/a` is 6600–6610
  mas/yr (measured 6601.8 ± 18.3, an axiom with an error bar: within), and the frame-dragging
  rate for a polar orbit `G I ω/(2c²a³)` is 40.7–40.9 mas/yr; projected on the guide-star axis
  (× 0.957) 39.0–39.2, inside the measured 37.2 ± 7.2.
-/

namespace WikiPhysics.Gravitoelectromagnetism

open WikiPhysics

/-- `∇·(−∇φ) = −4πGρ` is `∇²φ = 4πGρ`. -/
theorem poisson_sign (lapPhi G ρ : ℝ) : -lapPhi = -4 * Real.pi * G * ρ ↔ lapPhi = 4 * Real.pi * G * ρ := by
  constructor <;> intro h <;> linarith

/-- Equatorial field of a uniform rotating sphere. -/
theorem equator_field (G m R ω c : ℝ) (hR : R ≠ 0) (hc : c ≠ 0) :
    G / (2 * c ^ 2) * (2 / 5 * m * R ^ 2 * ω) / R ^ 3 = G * m * ω / (5 * c ^ 2 * R) := by
  field_simp <;> ring

/-- With `g₀ = Gm/R²` and `ω = 2π/T`. -/
theorem equator_field_g (G m R T c : ℝ) (hR : R ≠ 0) (hc : c ≠ 0) (hT : T ≠ 0) :
    G * m * (2 * Real.pi / T) / (5 * c ^ 2 * R) = 2 * Real.pi * R * (G * m / R ^ 2) / (5 * c ^ 2 * T) := by
  field_simp <;> ring

/-- Earth (GM = 3.986 × 10¹⁴, R = 6.371 × 10⁶ m, ω = 7.2921 × 10⁻⁵ s⁻¹), s⁻¹. -/
theorem earth_field : 1.0e-14 < 3.986004418e14 * 7.2921e-5 / (5 * c ^ 2 * 6.371e6) ∧
    3.986004418e14 * 7.2921e-5 / (5 * c ^ 2 * 6.371e6) < 1.02e-14 := by
  unfold c; norm_num

/-- Seconds per Julian year times milliarcseconds per radian. -/
def k : ℝ := 3.15576e7 * 206264806.2

/-- Orbital speed of Gravity Probe B (a = 7027 km): between 7531 and 7532 m/s. -/
theorem gpb_speed (v : ℝ) (hv : 0 < v) (h : v ^ 2 = 3.986004418e14 / 7.027e6) : 7531 < v ∧ v < 7532 := by
  constructor <;> nlinarith [h]

theorem geodetic (v : ℝ) (hv : 0 < v) (h : v ^ 2 = 3.986004418e14 / 7.027e6) :
    6600 < 1.5 * (3.986004418e14 / 7.027e6 ^ 2) * v / c ^ 2 * k ∧
    1.5 * (3.986004418e14 / 7.027e6 ^ 2) * v / c ^ 2 * k < 6610 := by
  obtain ⟨h1, h2⟩ := gpb_speed v hv h
  unfold c k
  constructor <;> nlinarith

/-- Geodetic precession measured by Gravity Probe B, mas/yr. -/
axiom geodetic_meas : ℝ
axiom geodetic_meas_bar : (pm 6601.8 18.3).mem geodetic_meas

theorem geodetic_within_error_bar (v : ℝ) (hv : 0 < v) (h : v ^ 2 = 3.986004418e14 / 7.027e6) :
    (pm 6601.8 18.3).mem (1.5 * (3.986004418e14 / 7.027e6 ^ 2) * v / c ^ 2 * k) := by
  obtain ⟨h1, h2⟩ := geodetic v hv h
  constructor <;> norm_num <;> linarith

/-- Frame dragging for a polar orbit, `G I ω/(2c²a³)` with G = 6.6743e-11, I = 8.034e37 kg m². -/
theorem frame_dragging : 40.7 < 6.6743e-11 * 8.034e37 * 7.2921e-5 / (2 * c ^ 2 * 7.027e6 ^ 3) * k ∧
    6.6743e-11 * 8.034e37 * 7.2921e-5 / (2 * c ^ 2 * 7.027e6 ^ 3) * k < 40.9 := by
  unfold c k; norm_num

/-- Frame dragging measured by Gravity Probe B, mas/yr. -/
axiom fd_meas : ℝ
axiom fd_meas_bar : (pm 37.2 7.2).mem fd_meas

/-- Projected prediction `0.957 × [40.7, 40.9]` lies in [30.0, 44.4]. -/
theorem frame_dragging_within_error_bar :
    (pm 37.2 7.2).lo < 0.957 * 40.7 ∧ 0.957 * 40.9 < (pm 37.2 7.2).hi := by
  simp only [pm]; norm_num

/-- Newtonian gravity predicts no geodetic precession at all (`Ω = 0`). The measured value excludes it:
0 lies below the error bar, more than 360 standard deviations away. -/
theorem newton_excluded : ¬ (pm 6601.8 18.3).mem 0 ∧ (360 : ℝ) < (6601.8 - 0) / 18.3 := by
  simp only [pm, Bar.mem]; constructor <;> norm_num

/-- Likewise Newtonian gravity has no frame dragging; the measured 37.2 ± 7.2 excludes zero by 5 σ. -/
theorem newton_no_frame_dragging : ¬ (pm 37.2 7.2).mem 0 ∧ (5 : ℝ) < 37.2 / 7.2 := by
  simp only [pm, Bar.mem]; constructor <;> norm_num

end WikiPhysics.Gravitoelectromagnetism
