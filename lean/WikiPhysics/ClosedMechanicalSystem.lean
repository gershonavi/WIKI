import WikiPhysics.Basic

/-!
# Closed mechanical system (מערכת סגורה (מכניקה))

* **Measured input (our bar).** The Earth/Moon mass ratio. The IAU 2009 system of astronomical
  constants gives `μ = 81.30056…`; we use `81.3006 ± 0.001`, a bar that is **ours** and much wider
  than the published one. The mean Earth–Moon distance `384 400 km` and the Earth's mean radius
  `6371 km` are approximate inputs (definitions).
* **Exclusion theorems.** The Earth–Moon barycentre, at distance `d/(1 + μ)` from the Earth's
  centre, lies between 4669 and 4672 km from it (`barycentre_bounds`): it is neither at the centre
  of the Earth nor outside it (`barycentre_inside_earth`, `barycentre_not_at_centre`).
* **Exact theory.**
  - two bodies with internal forces `F` and `−F` have constant total momentum (`HasDerivAt`);
  - the centre of mass of a closed system moves uniformly: `R(t) = R₀ + (P/M) t`;
  - the elastic 1-D collision formulas conserve momentum and kinetic energy (general `ring`
    identities), and the kinetic energy lost in a perfectly inelastic collision is `μ v_rel²/2`;
  - equal masses in an elastic 2-D collision leave at right angles (`v₁'·v₂' = 0`).
* **Arithmetic of the worked examples.** The 2 kg / 1 kg collision (1 and 4 m/s, 3 J lost when
  sticking), the boat (1.5 m), the three-portion rocket (`u (1/4 + 1/3 + 1/2) = 1083.3 m/s`) and the
  Tsiolkovsky value `u ln 4 ∈ (1386.29, 1386.30) m/s` for `u = 1000 m/s` (Mathlib's bounds on `ln 2`).
* **Not checked.** Noether's theorem itself, the Lagrangian derivations and the continuous rocket
  integral are not formalised; only their results are used.
-/

namespace WikiPhysics.ClosedMechanicalSystem
open WikiPhysics

noncomputable section

/-! ## Momentum conservation for two bodies -/

theorem momentum_conserved (p1 p2 F : ℝ → ℝ) (t : ℝ)
    (h1 : HasDerivAt p1 (F t) t) (h2 : HasDerivAt p2 (-F t) t) :
    HasDerivAt (fun s => p1 s + p2 s) 0 t := by
  have := h1.add h2
  first | (convert this using 1; ring) | simpa using this

/-- Centre of mass of a closed system: R(t) = R₀ + (P/M)t has velocity P/M. -/
theorem com_uniform (R0 P M t : ℝ) :
    HasDerivAt (fun s => R0 + P / M * s) (P / M) t := by
  have := ((hasDerivAt_id' t).const_mul (P / M)).const_add R0
  first | (convert this using 1; ring) | simpa using this

/-! ## Collisions -/

/-- Elastic 1-D collision: final velocities. -/
def v1f (m1 m2 v1 v2 : ℝ) : ℝ := ((m1 - m2) * v1 + 2 * m2 * v2) / (m1 + m2)
def v2f (m1 m2 v1 v2 : ℝ) : ℝ := ((m2 - m1) * v2 + 2 * m1 * v1) / (m1 + m2)

theorem elastic_momentum (m1 m2 v1 v2 : ℝ) (hm : m1 + m2 ≠ 0) :
    m1 * v1f m1 m2 v1 v2 + m2 * v2f m1 m2 v1 v2 = m1 * v1 + m2 * v2 := by
  unfold v1f v2f
  first | (field_simp; ring) | field_simp

theorem elastic_energy (m1 m2 v1 v2 : ℝ) (hm : m1 + m2 ≠ 0) :
    m1 * (v1f m1 m2 v1 v2) ^ 2 + m2 * (v2f m1 m2 v1 v2) ^ 2 = m1 * v1 ^ 2 + m2 * v2 ^ 2 := by
  unfold v1f v2f
  first | (field_simp; ring) | field_simp

/-- The worked example: 2 kg at 3 m/s hits 1 kg at rest. -/
theorem worked_elastic : v1f 2 1 3 0 = 1 ∧ v2f 2 1 3 0 = 4 := by
  unfold v1f v2f
  constructor <;> norm_num

/-- Perfectly inelastic: the kinetic energy lost is (1/2) μ (v1 − v2)², μ = m1 m2/(m1 + m2). -/
theorem inelastic_loss (m1 m2 v1 v2 : ℝ) (hm : m1 + m2 ≠ 0) :
    m1 * v1 ^ 2 / 2 + m2 * v2 ^ 2 / 2 - (m1 + m2) * ((m1 * v1 + m2 * v2) / (m1 + m2)) ^ 2 / 2
      = m1 * m2 / (m1 + m2) * (v1 - v2) ^ 2 / 2 := by
  first | (field_simp; ring) | field_simp

theorem worked_inelastic :
    (2 : ℝ) * 3 ^ 2 / 2 + 1 * 0 ^ 2 / 2 - (2 + 1) * ((2 * 3 + 1 * 0) / (2 + 1)) ^ 2 / 2 = 3 := by
  norm_num

/-- Equal masses, target at rest, elastic, in 2-D: with momentum u = a + b and energy
|u|² = |a|² + |b|², the two outgoing velocities are perpendicular. -/
theorem right_angle (ux uy ax ay bx byy : ℝ)
    (hx : ux = ax + bx) (hy : uy = ay + byy)
    (hE : ux ^ 2 + uy ^ 2 = ax ^ 2 + ay ^ 2 + bx ^ 2 + byy ^ 2) :
    ax * bx + ay * byy = 0 := by
  subst hx hy
  nlinarith [hE]

/-! ## The boat -/

/-- A 60 kg person walks 4 m on a 100 kg boat: the boat moves m L/(m + M) = 1.5 m. -/
theorem boat : (60 : ℝ) * 4 / (60 + 100) = 1.5 := by norm_num

/-! ## Rocket -/

/-- Three 1 kg portions thrown from a 4 kg rocket at u relative speed: u/4 + u/3 + u/2. -/
theorem three_portions (u : ℝ) : u / 4 + u / 3 + u / 2 = 13 * u / 12 := by ring

theorem three_portions_value : (1083.3 : ℝ) < 13 * 1000 / 12 ∧ (13 : ℝ) * 1000 / 12 < 1083.4 := by
  constructor <;> norm_num

/-- One portion of 3 kg: 1·v = 3·(u − v) gives v = 3u/4. -/
theorem one_portion (u v : ℝ) (h : v = 3 * (u - v)) : v = 3 * u / 4 := by linarith

/-- Tsiolkovsky with u = 1000 m/s and mass ratio 4: u ln 4. -/
theorem tsiolkovsky_value :
    (1386.29 : ℝ) < 1000 * Real.log 4 ∧ 1000 * Real.log 4 < 1386.30 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [h4]
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  constructor <;> linarith

/-- The continuous result exceeds the three-portion one. -/
theorem continuous_beats_portions : 13 * 1000 / 12 < 1000 * Real.log 4 := by
  have := tsiolkovsky_value.1
  have : (13 : ℝ) * 1000 / 12 < 1083.4 := three_portions_value.2
  linarith

/-! ## Earth–Moon barycentre -/

/-- Earth/Moon mass ratio (our bar). -/
axiom mu : ℝ
axiom mu_bar : (pm 81.3006 0.001).mem mu

/-- Mean Earth–Moon distance, km (approximate input). -/
def dEM : ℝ := 384400
/-- Earth's mean radius, km. -/
def REarth : ℝ := 6371

/-- Distance of the barycentre from the Earth's centre: d · M_Moon/(M_Earth + M_Moon). -/
def bary : ℝ := dEM / (1 + mu)

theorem barycentre_bounds : (4669 : ℝ) < bary ∧ bary < 4672 := by
  have h1 : 81.3006 - 0.001 ≤ mu := mu_bar.1
  have h2 : mu ≤ 81.3006 + 0.001 := mu_bar.2
  have hp : 0 < 1 + mu := by linarith
  unfold bary dEM
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem barycentre_inside_earth : bary < REarth := by
  have := barycentre_bounds.2
  unfold REarth; linarith

theorem barycentre_not_at_centre : 0 < bary := by
  have := barycentre_bounds.1
  linarith

end

end WikiPhysics.ClosedMechanicalSystem
