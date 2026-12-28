import WikiPhysics.Basic

/-!
# Boltzmann equation — משוואת בולצמן

* `free_streaming`: f(t) = g(x − v t) satisfies ∂f/∂t = −v ∂f/∂x.
* `collision_symmetrised`: the four-fold symmetrisation of the collision sum (algebra for one collision).
* `h_theorem_pointwise`: (ln x − ln y)(y − x) ≤ 0 for x, y > 0, the sign that makes H decrease.
* `four_directions`: in the four-direction model the difference a − b obeys d' = −2 k s d; `four_directions_solution` checks the exponential.
* `bgk_viscosity`, `bgk_heat`, `bgk_eucken`, `chapman_enskog_eucken`: algebra of the transport coefficients.

**Experimental axioms**
* viscosity of argon at 25 °C, 22.5666 ± 0.0060 µPa s (Berg & Moldover 2012, published standard uncertainty);
* thermal conductivity of argon at 300 K, 17.61 ± 0.10 mW/(m K) (Roder et al. 2000, published, coverage factor 2).
The factor 1.00526 that carries the viscosity from 298.15 K to 300 K is (300/298.15)^0.85 with the exponent given by Berg & Moldover.
`argon_conductivity_within_error_bar`: κ = (5/2) η c_v computed from the central viscosity lies inside the bar of κ.
`argon_agreement`: over both bars prediction and measurement differ by less than 0.21 mW/(m K) (1.2 %). `bgk_excluded`: the factor 5/3 of the BGK model is far outside the bar.

**Not checked:** the derivation of 5/2 (first Sonine approximation), existence of solutions, molecular chaos.
-/

namespace WikiPhysics.BoltzmannEquation

noncomputable section

theorem free_streaming (g : ℝ → ℝ) (g' x v t : ℝ) (h : HasDerivAt g g' (x - v * t)) :
    HasDerivAt (fun s : ℝ => g (x - v * s)) (-v * g') t := by
  have h1 : HasDerivAt (fun s : ℝ => x - v * s) (-v) t := by
    have h2 := ((hasDerivAt_id' t).const_mul v).const_sub x
    convert h2 using 1
    ring
  have h3 := h.comp t h1
  convert h3 using 1
  ring

/-- the average of the four equivalent forms -/
theorem collision_symmetrised (c1 c2 d1 d2 G : ℝ) :
    (c1 * G + c2 * G + d1 * (-G) + d2 * (-G)) / 4 = 1 / 4 * (c1 + c2 - d1 - d2) * G := by ring

theorem h_theorem_pointwise (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : (Real.log x - Real.log y) * (y - x) ≤ 0 := by
  rcases le_total x y with h | h
  · have := Real.log_le_log hx h
    nlinarith
  · have := Real.log_le_log hy h
    nlinarith

theorem four_directions (a b k : ℝ) : k * (b ^ 2 - a ^ 2) - k * (a ^ 2 - b ^ 2) = -2 * k * (a + b) * (a - b) := by ring

theorem four_directions_solution (d0 k s t : ℝ) :
    HasDerivAt (fun r : ℝ => d0 * Real.exp (-2 * k * s * r)) (-2 * k * s * (d0 * Real.exp (-2 * k * s * t))) t := by
  have h1 : HasDerivAt (fun r : ℝ => -2 * k * s * r) (-2 * k * s) t := by
    have h2 := (hasDerivAt_id' t).const_mul (-2 * k * s)
    convert h2 using 1
    ring
  have h3 := (h1.exp).const_mul d0
  convert h3 using 1
  ring

/-- P_xy = −τ m²/(kT) n (kT/m)² u′ = −n k T τ u′ -/
theorem bgk_viscosity (n m k T τ u : ℝ) (hm : m ≠ 0) (hk : k ≠ 0) (hT : T ≠ 0) :
    -τ * (m ^ 2 / (k * T)) * n * (k * T / m) * (k * T / m) * u = -(n * k * T * τ) * u := by
  first | (field_simp; done) | (field_simp; ring1)

theorem bgk_heat (n m k T : ℝ) (hm : m ≠ 0) :
    1 / 2 * m * n * (35 / 2 - 5 / 2 * 5) * (k * T / m) ^ 2 = 5 * n * k ^ 2 * T ^ 2 / (2 * m) := by
  first | (field_simp; done) | (field_simp; ring1) | (field_simp; norm_num)

theorem bgk_eucken (n m k T τ : ℝ) (hn : n ≠ 0) (hm : m ≠ 0) (hk : k ≠ 0) (hT : T ≠ 0) (hτ : τ ≠ 0) :
    (5 * n * k ^ 2 * T * τ / (2 * m)) / ((n * k * T * τ) * (3 * k / (2 * m))) = 5 / 3 := by
  first | (field_simp; done) | (field_simp; ring1) | (field_simp; norm_num)

axiom eta_Ar : ℝ
/-- Pa s at 298.15 K, published standard uncertainty -/
axiom eta_Ar_bar : (pm 22.5666e-6 0.0060e-6).mem eta_Ar
axiom kappa_Ar : ℝ
/-- W/(m K) at 300 K, published expanded uncertainty (k = 2) -/
axiom kappa_Ar_bar : (pm 17.61e-3 0.10e-3).mem kappa_Ar

/-- F · η(300 K) · (3/2)R/M -/
def kappaPred (F eta : ℝ) : ℝ := F * (eta * 1.00526) * (3 / 2 * R / 0.039948)

theorem argon_conductivity_within_error_bar : (pm 17.61e-3 0.10e-3).mem (kappaPred (5 / 2) 22.5666e-6) := by
  unfold kappaPred R kB NA; constructor <;> norm_num

theorem argon_agreement : |kappaPred (5 / 2) eta_Ar - kappa_Ar| < 0.21e-3 := by
  obtain ⟨a, b⟩ := eta_Ar_bar
  obtain ⟨p, q⟩ := kappa_Ar_bar
  have e : kappaPred (5 / 2) eta_Ar = eta_Ar * kappaPred (5 / 2) 1 := by unfold kappaPred; ring
  have k1 : (784 : ℝ) < kappaPred (5 / 2) 1 := by unfold kappaPred R kB NA; norm_num
  have k2 : kappaPred (5 / 2) 1 < (784.7 : ℝ) := by unfold kappaPred R kB NA; norm_num
  have a' : (22.5606e-6 : ℝ) ≤ eta_Ar := le_trans (by norm_num) a
  have b' : eta_Ar ≤ (22.5726e-6 : ℝ) := le_trans b (by norm_num)
  have p' : (17.51e-3 : ℝ) ≤ kappa_Ar := le_trans (by norm_num) p
  have q' : kappa_Ar ≤ (17.71e-3 : ℝ) := le_trans q (by norm_num)
  have u1 : (22.5606e-6 : ℝ) * 784 < eta_Ar * kappaPred (5 / 2) 1 := by nlinarith
  have u2 : eta_Ar * kappaPred (5 / 2) 1 < (22.5726e-6 : ℝ) * 784.7 := by nlinarith
  have w1 : (17.68e-3 : ℝ) < 22.5606e-6 * 784 := by norm_num
  have w2 : (22.5726e-6 : ℝ) * 784.7 < 17.715e-3 := by norm_num
  rw [e, abs_lt]; constructor <;> linarith

theorem bgk_excluded : kappaPred (5 / 3) 22.5666e-6 < (12e-3 : ℝ) ∧ (12e-3 : ℝ) < kappa_Ar := by
  obtain ⟨p, _⟩ := kappa_Ar_bar
  constructor
  · unfold kappaPred R kB NA; norm_num
  · exact lt_of_lt_of_le (by norm_num) p

end

end WikiPhysics.BoltzmannEquation
