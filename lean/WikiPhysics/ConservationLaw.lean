import WikiPhysics.Basic

/-!
# Conservation law — חוק שימור

* `sticky`, `elastic`: the two collisions; `elastic_general`: v₁ = (m₁−m₂)u/(m₁+m₂), v₂ = 2m₁u/(m₁+m₂) conserve momentum and energy.
* `travelling_wave_continuity`: ρ = f(x − vt), j = vρ solves ∂ρ/∂t + ∂j/∂x = 0.
* `energy_from_time_symmetry`: d/dt(p q̇ − L) = 0 from the Euler–Lagrange equation when L has no explicit time dependence
  (written with the chain rule as a hypothesis on the derivatives).
* `skater`: angular momentum example; `one_photon_no_pair`: a massless momentum cannot equal the sum for a pair at rest.

**Experimental axiom**: the end-point energy of the electrons in free-neutron decay, 0.782 ± 0.013 MeV (the classic direct
measurement of Robson, 1951; value and bar entered from memory). `endpoint_within_error_bar`: the mass difference
939.56542 − 938.27209 − 0.51100 MeV falls in the bar.

**Not checked:** Noether's theorem in general, the shape of the beta spectrum in the figure, the proton-lifetime limit.
-/

namespace WikiPhysics.ConservationLaw

noncomputable section

theorem sticky : (2 : ℚ) * 3 = 3 * 2 ∧ (1 / 2 : ℚ) * 2 * 3 ^ 2 = 9 ∧ (1 / 2 : ℚ) * 3 * 2 ^ 2 = 6 := by norm_num

theorem elastic (v1 v2 : ℝ) (hp : 2 * 3 = 2 * v1 + v2) (he : 9 = v1 ^ 2 + v2 ^ 2 / 2) : v1 = 3 ∨ (v1 = 1 ∧ v2 = 4) := by
  have h2 : v2 = 6 - 2 * v1 := by linarith
  subst h2
  have h3 : (v1 - 3) * (v1 - 1) = 0 := by linarith [he]
  rcases mul_eq_zero.mp h3 with h | h
  · left; linarith
  · right; constructor <;> linarith

theorem elastic_general (m1 m2 u : ℝ) (h : m1 + m2 ≠ 0) :
    m1 * ((m1 - m2) * u / (m1 + m2)) + m2 * (2 * m1 * u / (m1 + m2)) = m1 * u ∧
    m1 * ((m1 - m2) * u / (m1 + m2)) ^ 2 + m2 * (2 * m1 * u / (m1 + m2)) ^ 2 = m1 * u ^ 2 := by
  constructor
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff h]; ring
  · rw [div_pow, div_pow, mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff (pow_ne_zero 2 h)]; ring

theorem travelling_wave_continuity (f f' : ℝ → ℝ) (v x t : ℝ) (hf : ∀ y, HasDerivAt f (f' y) y) :
    ∃ a b : ℝ, HasDerivAt (fun s => f (x - v * s)) a t ∧ HasDerivAt (fun y => v * f (y - v * t)) b x ∧ a + b = 0 := by
  refine ⟨f' (x - v * t) * (-v), v * (f' (x - v * t) * 1), ?_, ?_, by ring⟩
  · have h1 : HasDerivAt (fun s : ℝ => x - v * s) (-v) t := by
      simpa using ((hasDerivAt_id t).const_mul v).const_sub x
    exact (hf (x - v * t)).comp t h1
  · have h1 : HasDerivAt (fun y : ℝ => y - v * t) 1 x := (hasDerivAt_id x).sub_const (v * t)
    exact ((hf (x - v * t)).comp x h1).const_mul v

theorem energy_from_time_symmetry (p qd L : ℝ → ℝ) (pd qdd Lq : ℝ) (t : ℝ) (hp : HasDerivAt p pd t) (hq : HasDerivAt qd qdd t)
    (hL : HasDerivAt L (Lq * qd t + p t * qdd) t) (EL : pd = Lq) : HasDerivAt (fun s => p s * qd s - L s) 0 t := by
  have h := (hp.mul hq).sub hL
  convert h using 1
  rw [EL]; ring

theorem skater : |4 / 1.5 - (2.67 : ℝ)| < 0.01 ∧ (1.5 * (4 / 1.5) ^ 2 : ℝ) / (4 * 1 ^ 2) = 4 / 1.5 := by
  constructor
  · rw [abs_lt]; constructor <;> norm_num
  · norm_num

/-- a photon has E = p (c = 1); a pair in its centre-of-mass frame has p = 0 and E ≥ 2m > 0 -/
theorem one_photon_no_pair (E p m : ℝ) (hm : 0 < m) (photon : E = |p|) (rest : p = 0) (pair : 2 * m ≤ E) : False := by
  rw [rest, abs_zero] at photon; linarith

axiom endpoint : ℝ
/-- MeV -/
axiom endpoint_bar : (pm 0.782 0.013).mem endpoint

theorem endpoint_within_error_bar : (pm 0.782 0.013).mem (939.56542 - 938.27209 - 0.51100) := by
  constructor <;> norm_num [pm]

end

end WikiPhysics.ConservationLaw
