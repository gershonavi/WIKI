import WikiPhysics.Basic
import WikiPhysics.GravityProbeB

/-!
# Riemann curvature tensor (טנזור רימן)

* **Loop formula (`loop_second_order`).** In any (noncommutative) ring, with `A = Γ_a`, `B = Γ_b` and the
  derivative terms `aA = ∂_aΓ_a`, `bB = ∂_bΓ_b`, `aB = ∂_aΓ_b`, `bA = ∂_bΓ_a`, the second-order part of
  `P₄P₃P₂P₁` is `−(aB − bA + AB − BA)` (stated after multiplying by 2, to avoid halves).
* **Sphere.** `d_gamma` and `sphere_component`: `R^θ_φθφ = sin²θ`; `sphere_gauss`: `K = 1/a²`;
  `octant`: `K · area = π/2` equals the angular excess; `jacobi_sphere`: `ξ = sin(s/a)` has
  second derivative `−ξ/a²`.
* **Counting.** `component_count`: `M(M+1)/2 − C(n,4) = n²(n²−1)/12`, with the values 0, 1, 6, 20.
* **Constant curvature.** `space_form_symmetries`: `K(g_ac g_bd − g_ad g_bc)` has all the algebraic symmetries.
* **Schwarzschild.** `vacuum_trace` (2 − 1 − 1 = 0), `kretschmann` (48 m²/r⁶, and 12/r_s⁴ at the horizon),
  and the worked tidal numbers. The components themselves are quoted, not derived here.
* **Gyroscope.** `spin_radial_equation` (elimination of `S^t`), `spin_solution` (the solution oscillates at
  `ω√(1 − 3m/r)`), and `geodetic_within_error_bar`: the leading rate, `(3/2) m ω / r`, converted to mas/yr,
  lies inside the published ±1σ bar.

**Experimental axiom.** `GravityProbeB.geo_meas` from the module `GravityProbeB`: 6601.8 ± 18.3 mas/yr, the
published bar (Everitt et al., PRL 106, 221101, 2011). Inputs: `GM` of the Earth and the orbit radius 7027 km,
treated as exact; oblateness is ignored.
**Not checked:** the general tensor identities on a manifold (Ricci identity, Bianchi identities), Schur's lemma
and the theorem that vanishing curvature implies flatness.
-/

namespace WikiPhysics.RiemannTensor

open Real

noncomputable section

theorem loop_second_order {S : Type*} [Ring S] (A B aA bB aB bA : S) :
    (A * A - aA) + (B * B - bB - 2 * aB) + (A * A + aA + 2 * bA) + (B * B + bB)
      + 2 * (B * A - B * B - B * A - A * B - A * A + B * A)
      = -(2 * (aB - bA + A * B - B * A)) := by
  noncomm_ring

theorem d_gamma (θ : ℝ) :
    HasDerivAt (fun t => -(Real.sin t * Real.cos t)) (Real.sin θ ^ 2 - Real.cos θ ^ 2) θ := by
  have h := ((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)).neg
  refine h.congr_deriv ?_
  ring

theorem sphere_component (θ : ℝ) (hs : Real.sin θ ≠ 0) :
    (Real.sin θ ^ 2 - Real.cos θ ^ 2) - (-(Real.sin θ * Real.cos θ)) * (Real.cos θ / Real.sin θ)
      = Real.sin θ ^ 2 := by
  have e : (-(Real.sin θ * Real.cos θ)) * (Real.cos θ / Real.sin θ) = -(Real.cos θ ^ 2) := by
    first | (field_simp; ring) | field_simp
  rw [e]; ring

theorem sphere_gauss (a s : ℝ) (ha : a ≠ 0) (hs : s ≠ 0) :
    (a ^ 2 * s ^ 2) / (a ^ 4 * s ^ 2) = 1 / a ^ 2 := by
  first | (field_simp; ring) | field_simp

theorem octant (a : ℝ) (ha : a ≠ 0) :
    1 / a ^ 2 * (4 * π * a ^ 2 / 8) = π / 2 ∧ 3 * (π / 2) - π = π / 2 := by
  constructor
  · have h : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
    calc 1 / a ^ 2 * (4 * π * a ^ 2 / 8) = (a ^ 2 / a ^ 2) * (π / 2) := by ring
      _ = π / 2 := by rw [div_self h, one_mul]
  · ring

theorem jacobi_sphere (k s : ℝ) :
    HasDerivAt (fun t => Real.sin (k * t)) (k * Real.cos (k * s)) s ∧
    HasDerivAt (fun t => k * Real.cos (k * t)) (-(k ^ 2) * Real.sin (k * s)) s := by
  have l : HasDerivAt (fun t : ℝ => k * t) k s := by
    simpa using (hasDerivAt_id s).const_mul k
  constructor
  · refine l.sin.congr_deriv ?_
    ring
  · refine (l.cos.const_mul k).congr_deriv ?_
    ring

theorem component_count (n : ℝ) :
    (n * (n - 1) / 2) * (n * (n - 1) / 2 + 1) / 2 - n * (n - 1) * (n - 2) * (n - 3) / 24
      = n ^ 2 * (n ^ 2 - 1) / 12 := by ring

theorem component_values :
    (1 : ℝ) ^ 2 * (1 ^ 2 - 1) / 12 = 0 ∧ (2 : ℝ) ^ 2 * (2 ^ 2 - 1) / 12 = 1 ∧
    (3 : ℝ) ^ 2 * (3 ^ 2 - 1) / 12 = 6 ∧ (4 : ℝ) ^ 2 * (4 ^ 2 - 1) / 12 = 20 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- The curvature tensor of a space form. -/
def sf {ι : Type*} (K : ℝ) (g : ι → ι → ℝ) (a b c d : ι) : ℝ :=
  K * (g a c * g b d - g a d * g b c)

theorem space_form_symmetries {ι : Type*} (K : ℝ) (g : ι → ι → ℝ) (hg : ∀ i j, g i j = g j i)
    (a b c d : ι) :
    sf K g a b c d = -sf K g a b d c ∧ sf K g a b c d = -sf K g b a c d ∧
    sf K g a b c d = sf K g c d a b ∧
    sf K g a b c d + sf K g a c d b + sf K g a d b c = 0 := by
  unfold sf
  refine ⟨by ring, by ring, ?_, ?_⟩
  · rw [hg c a, hg d b, hg c b, hg d a]; ring
  · rw [hg c b, hg d b, hg d c]; ring

theorem vacuum_trace (GM r : ℝ) : 2 * GM / r ^ 3 - GM / r ^ 3 - GM / r ^ 3 = 0 := by ring

theorem kretschmann (m r : ℝ) (hr : r ≠ 0) :
    4 * ((-(2 * m / r ^ 3)) ^ 2 + (m / r ^ 3) ^ 2 + (m / r ^ 3) ^ 2 + (2 * m / r ^ 3) ^ 2
      + (-(m / r ^ 3)) ^ 2 + (-(m / r ^ 3)) ^ 2) = 48 * m ^ 2 / r ^ 6 := by
  first | (field_simp; ring) | field_simp

theorem kretschmann_horizon (m : ℝ) (hm : m ≠ 0) :
    48 * m ^ 2 / (2 * m) ^ 6 = 12 / (2 * m) ^ 4 := by
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-! ## Tidal numbers -/

theorem tide_earth :
    3.08e-6 < 2 * (3.986e14 : ℝ) / 6.371e6 ^ 3 ∧ 2 * (3.986e14 : ℝ) / 6.371e6 ^ 3 < 3.09e-6 ∧
    3.4e-23 < 2 * (3.986e14 : ℝ) / 6.371e6 ^ 3 / 299792458 ^ 2 ∧
    2 * (3.986e14 : ℝ) / 6.371e6 ^ 3 / 299792458 ^ 2 < 3.5e-23 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem tide_horizon_formula (GM c : ℝ) (hG : GM ≠ 0) (hc : c ≠ 0) :
    2 * GM / (2 * GM / c ^ 2) ^ 3 = c ^ 2 / (2 * GM / c ^ 2) ^ 2 := by
  have h : 2 * GM / c ^ 2 ≠ 0 := by positivity
  rw [div_eq_div_iff (pow_ne_zero 3 h) (pow_ne_zero 2 h)]
  have e : 2 * GM = c ^ 2 * (2 * GM / c ^ 2) := by
    first | (field_simp; ring) | field_simp
  set x := 2 * GM / c ^ 2 with hx
  rw [e]; ring

theorem tide_black_holes :
    1.02e8 < (299792458 : ℝ) ^ 2 / 29.53e3 ^ 2 ∧ (299792458 : ℝ) ^ 2 / 29.53e3 ^ 2 < 1.04e8 ∧
    5.5e-4 < (299792458 : ℝ) ^ 2 / (29.53e3 * 4.3e5) ^ 2 ∧
    (299792458 : ℝ) ^ 2 / (29.53e3 * 4.3e5) ^ 2 < 5.7e-4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-! ## Gyroscope on a circular orbit (c = 1, m = GM) -/

/-- Eliminating `S^t` with `(1 − 2m/r) S^t = r² ω S^φ` leaves `(r − 3m) ω S^φ`. -/
theorem spin_radial_equation (m r ω St Sp : ℝ) (hr : r ≠ 0)
    (h : (1 - 2 * m / r) * St = r ^ 2 * ω * Sp) :
    -(1 - 2 * m / r) * (m / r ^ 2) * St + (r - 2 * m) * ω * Sp = (r - 3 * m) * ω * Sp := by
  have e : -(1 - 2 * m / r) * (m / r ^ 2) * St = -(m / r ^ 2) * ((1 - 2 * m / r) * St) := by ring
  rw [e, h]
  have e2 : -(m / r ^ 2) * (r ^ 2 * ω * Sp) = -(m * ω * Sp) := by
    first | (field_simp; ring) | field_simp
  rw [e2]; ring

/-- `S^r = cos Ωt`, `S^φ = −(ω/(rΩ)) sin Ωt` solves both transport equations when `Ω² = ω²(1 − 3m/r)`. -/
theorem spin_solution (m r ω Ω t : ℝ) (hr : r ≠ 0) (hΩ : Ω ≠ 0)
    (h : Ω ^ 2 = ω ^ 2 * (1 - 3 * m / r)) :
    HasDerivAt (fun s => Real.cos (Ω * s))
      ((r - 3 * m) * ω * (-(ω / (r * Ω)) * Real.sin (Ω * t))) t ∧
    HasDerivAt (fun s => -(ω / (r * Ω)) * Real.sin (Ω * s)) (-(ω / r) * Real.cos (Ω * t)) t := by
  have l : HasDerivAt (fun s : ℝ => Ω * s) Ω t := by
    simpa using (hasDerivAt_id t).const_mul Ω
  constructor
  · refine l.cos.congr_deriv ?_
    have k : (r - 3 * m) * ω * (ω / (r * Ω)) = Ω := by
      have k1 : (r - 3 * m) * ω * (ω / (r * Ω)) = (ω ^ 2 * (1 - 3 * m / r)) / Ω := by
        first | (field_simp; ring) | field_simp
      rw [k1, ← h, pow_two, mul_div_assoc, div_self hΩ, mul_one]
    calc -Real.sin (Ω * t) * Ω = -Real.sin (Ω * t) * ((r - 3 * m) * ω * (ω / (r * Ω))) := by rw [k]
      _ = (r - 3 * m) * ω * (-(ω / (r * Ω)) * Real.sin (Ω * t)) := by ring
  · refine (l.sin.const_mul (-(ω / (r * Ω)))).congr_deriv ?_
    have k : ω / (r * Ω) * Ω = ω / r := by
      first | (field_simp; ring) | field_simp
    calc -(ω / (r * Ω)) * (Real.cos (Ω * t) * Ω) = -(ω / (r * Ω) * Ω) * Real.cos (Ω * t) := by ring
      _ = -(ω / r) * Real.cos (Ω * t) := by rw [k]

/-- `GM/c²` of the Earth is 4.435 mm; the angle per orbit `3πm/r` is 5.95e-9 rad. -/
theorem angle_per_orbit :
    4.434e-3 < (3.986004418e14 : ℝ) / 299792458 ^ 2 ∧ (3.986004418e14 : ℝ) / 299792458 ^ 2 < 4.436e-3 ∧
    5.94e-9 < 3 * π * 4.435e-3 / 7.027e6 ∧ 3 * π * 4.435e-3 / 7.027e6 < 5.96e-9 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

/-- `3πm/r` per orbit times `ω/2π` orbits per second is the rate `(3/2) m ω / r`. -/
theorem rate_from_angle (m r ω : ℝ) (hr : r ≠ 0) :
    3 * π * m / r * (ω / (2 * π)) = 3 / 2 * m * ω / r := by
  have hp := Real.pi_pos.ne'
  first | (field_simp; ring) | field_simp

/-- The holonomy prediction for a circular orbit (module `GravityProbeB`, `geo`) lies inside the published bar. -/
theorem geodetic_within_error_bar :
    (6601.8 - 18.3 : ℝ) < GravityProbeB.geo ∧ GravityProbeB.geo < 6601.8 + 18.3 ∧
    |GravityProbeB.geo - GravityProbeB.geo_meas| < 2 * 18.3 := by
  have h := GravityProbeB.geodetic_theory
  have m := GravityProbeB.geo_measured
  refine ⟨by linarith [h.1], by linarith [h.2], ?_⟩
  rw [abs_lt]
  constructor <;> linarith [h.1, h.2, m.1, m.2]

end

end WikiPhysics.RiemannTensor
