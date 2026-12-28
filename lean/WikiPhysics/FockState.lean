import WikiPhysics.Basic

/-!
# Fock state — מצב פוק

* `g2_fock`: n(n−1)/n² = 1 − 1/n; `g2_classical`: for a classical intensity taking two values, ⟨I²⟩ ≥ ⟨I⟩², so g² ≥ 1.
* `ladder_norms`: √(n+1)·√(n+1) = n+1, and a†a − a a† acts as −1 on level n; `ground_state`: x = e^{−x²/2} solves the annihilation equation.
* `hong_ou_mandel`: the two amplitudes for one photon in each output cancel and the other outcomes have probability 1/2 each.
* `survival`: ten photons at 90 % efficiency; `rabi_ratio`: numbers of the cavity example.

**Experimental axiom**: the anticorrelation parameter of a single-photon source, 0.18 ± 0.06, the published result of P. Grangier, G. Roger, A. Aspect,
Europhys. Lett. 1 (1986) 173. `classical_light_excluded`: it is below 1. `fock_prediction_below`: the ideal n = 1 value, 0, also lies below the measured
interval (the rest is accidental coincidences), so the experiment is an exclusion of classical waves and not a measurement of zero.

**Not checked:** infinite-dimensional operator domains, the Wigner function, multi-mode states.
-/

namespace WikiPhysics.FockState

noncomputable section

theorem g2_fock (n : ℝ) (hn : n ≠ 0) : n * (n - 1) / n ^ 2 = 1 - 1 / n := by
  first | (field_simp; done) | (field_simp; ring1)

theorem g2_classical (p a b : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : (p * a + (1 - p) * b) ^ 2 ≤ p * a ^ 2 + (1 - p) * b ^ 2 := by
  have h2 : 0 ≤ p * (1 - p) := mul_nonneg h0 (by linarith)
  nlinarith [mul_nonneg h2 (sq_nonneg (a - b))]

theorem ladder_norms (n : ℝ) (hn : 0 ≤ n) :
    Real.sqrt (n + 1) * Real.sqrt (n + 1) - Real.sqrt n * Real.sqrt n = 1 := by
  rw [Real.mul_self_sqrt (by linarith), Real.mul_self_sqrt hn]; ring

/-- ψ₀ = e^{−x²/2} satisfies ψ₀′ = −x ψ₀, i.e. (x + d/dx) ψ₀ = 0 -/
theorem ground_state (x : ℝ) : HasDerivAt (fun s : ℝ => Real.exp (-(s ^ 2 / 2))) (-x * Real.exp (-(x ^ 2 / 2))) x := by
  have h1 : HasDerivAt (fun s : ℝ => -(s ^ 2 / 2)) (-x) x := by
    have h := ((hasDerivAt_pow 2 x).div_const 2).neg
    convert h using 1
    push_cast; ring
  convert h1.exp using 1
  ring

/-- beam splitter: transmission amplitude t and reflection amplitude i r with t² = r² = 1/2; both transmitted minus both reflected -/
theorem hong_ou_mandel (t r : ℝ) (ht : t ^ 2 = 1 / 2) (hr : r ^ 2 = 1 / 2) :
    t * t - r * r = 0 ∧ (Real.sqrt 2 * (t * r)) ^ 2 = 1 / 2 := by
  constructor
  · nlinarith
  · have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have : (Real.sqrt 2 * (t * r)) ^ 2 = Real.sqrt 2 ^ 2 * t ^ 2 * r ^ 2 := by ring
    rw [this, h2, ht, hr]; norm_num

theorem survival : (0.348 : ℝ) < 0.9 ^ 10 ∧ (0.9 : ℝ) ^ 10 < 0.349 := by norm_num

theorem rabi_ratio : (66.4 : ℝ) ^ 2 < 47 ^ 2 * 2 ∧ (47 ^ 2 * 2 : ℝ) < 66.5 ^ 2 ∧ (94 : ℝ) ^ 2 = 47 ^ 2 * 4 := by norm_num

axiom alpha_1986 : ℝ
/-- published bar -/
axiom alpha_1986_bar : (pm 0.18 0.06).mem alpha_1986

theorem classical_light_excluded : alpha_1986 < 1 := by
  obtain ⟨_, b⟩ := alpha_1986_bar
  exact lt_of_le_of_lt b (by norm_num)

theorem fock_prediction_below : (1 : ℝ) * (1 - 1) / 1 ^ 2 < alpha_1986 := by
  obtain ⟨a, _⟩ := alpha_1986_bar
  exact lt_of_lt_of_le (by norm_num) a

end

end WikiPhysics.FockState
