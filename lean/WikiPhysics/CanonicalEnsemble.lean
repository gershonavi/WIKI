import WikiPhysics.Basic

/-!
# אנסמבל קנוני — derivations for small systems

* The Boltzmann factor from the bath: if `S_bath(E_tot − E) = S₀ − E/T`, the ratio of
  multiplicities `e^{S/k}` for two system energies is `e^{−(E₁ − E₂)/kT}`.
* Two-level system (levels 0 and ε): probabilities sum to 1, `⟨E⟩ = −d ln Z/dβ`
  (with a genuine derivative), and the variance `ε² p (1 − p)`.
* Harmonic oscillator: `Z = Σ qⁿ = 1/(1 − q)` for `q = e^{−βħω} < 1`.
* Fluctuations of `N` independent parts: relative width `σ/(μ√N)`.
-/

namespace WikiPhysics.CanonicalEnsemble
open WikiPhysics

/-- Boltzmann factor from a large bath: `e^{(S₀ − E₁/T)/k} / e^{(S₀ − E₂/T)/k} = e^{−(E₁−E₂)/(kT)}`. -/
theorem boltzmann_ratio (S0 E1 E2 T k : ℝ) (hT : T ≠ 0) (hk : k ≠ 0) :
    Real.exp ((S0 - E1 / T) / k) / Real.exp ((S0 - E2 / T) / k) = Real.exp (-(E1 - E2) / (k * T)) := by
  rw [← Real.exp_sub]
  congr 1
  field_simp <;> ring

/-! ### Two-level system -/

/-- Partition function `Z = 1 + e^{−βε}`; the two probabilities sum to 1. -/
theorem two_level_total (β ε : ℝ) :
    1 / (1 + Real.exp (-(β * ε))) + Real.exp (-(β * ε)) / (1 + Real.exp (-(β * ε))) = 1 := by
  have h : 1 + Real.exp (-(β * ε)) ≠ 0 := by positivity
  rw [div_add_div_same, div_self h]

/-- `d/dβ ln Z = −ε e^{−βε}/(1 + e^{−βε})`, so `⟨E⟩ = −d ln Z/dβ = ε e^{−βε}/Z`. -/
theorem two_level_energy (β ε : ℝ) :
    HasDerivAt (fun b => Real.log (1 + Real.exp (-(b * ε))))
      (-(ε * Real.exp (-(β * ε)) / (1 + Real.exp (-(β * ε))))) β := by
  have hpos : 0 < 1 + Real.exp (-(β * ε)) := by positivity
  have h1 : HasDerivAt (fun b => -(b * ε)) (-(1 * ε)) β := ((hasDerivAt_id' β).mul_const ε).neg
  have h2 := (h1.exp.const_add 1).log hpos.ne'
  exact h2.congr_deriv (by ring)

/-- Variance: with `p = e^{−βε}/Z`, `⟨E²⟩ − ⟨E⟩² = ε²p − (εp)² = ε² p (1 − p)`. -/
theorem two_level_variance (ε p : ℝ) : ε ^ 2 * p - (ε * p) ^ 2 = ε ^ 2 * p * (1 - p) := by ring

/-! ### Harmonic oscillator -/

/-- `Σ_{n ≥ 0} qⁿ = 1/(1 − q)` for `0 ≤ q < 1`. -/
theorem oscillator_Z (q : ℝ) (h0 : 0 ≤ q) (h1 : q < 1) : ∑' n : ℕ, q ^ n = 1 / (1 - q) := by
  rw [tsum_geometric_of_lt_one h0 h1, one_div]

/-- Mean occupation `⟨n⟩ = q/(1 − q) = 1/(e^{βħω} − 1)` (Planck): with `q = 1/x`. -/
theorem planck_form (x : ℝ) (hx : 1 < x) : (1 / x) / (1 - 1 / x) = 1 / (x - 1) := by
  have h0 : x ≠ 0 := by linarith
  have h1 : x - 1 ≠ 0 := by linarith
  field_simp <;> ring

/-! ### Fluctuations -/

/-- `N` independent identical parts: mean `Nμ`, standard deviation `√N σ`; the relative width is
`σ/(μ √N)`. -/
theorem relative_width (N μ σ : ℝ) (hN : 0 < N) (hμ : μ ≠ 0) :
    Real.sqrt N * σ / (N * μ) = σ / (μ * Real.sqrt N) := by
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN.le
  rw [div_eq_div_iff (mul_ne_zero hN.ne' hμ) (mul_ne_zero hμ hs.ne')]
  linear_combination (σ * μ) * hsq

/-- A mole of particles (`N = 6 × 10²³`): relative energy fluctuations of order `10⁻¹²`. -/
theorem mole_fluct : (1e-12 : ℝ) ^ 2 * 6e23 < 1 ∧ 1 < (2e-12 : ℝ) ^ 2 * 6e23 := by
  constructor <;> norm_num

end WikiPhysics.CanonicalEnsemble
