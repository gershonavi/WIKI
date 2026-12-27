import WikiPhysics.Basic

/-!
# Statistical ensemble (אנסמבל סטטיסטי)

Checks of the derivations and worked numbers in the article.

Exact statements:
* `stationary_fH`: a phase-space density that depends only on `H` is stationary: in one
  degree of freedom `{H, f(H)} = H_q (f' H_p) − H_p (f' H_q) = 0` (chain rule written out).
* `oscillator_time_average`: with `E = ½ m ω² A²`, `A²/2 = E/(m ω²)`.
* `neg_xlogx_deriv`: `d/dp (−p ln p) = −ln p − 1` (the entropy term in the
  maximum-entropy derivation); `lagrange_solution`: `−ln p − 1 − α − βE = 0` with `p > 0`
  forces `p = e^{−1−α−βE}`.
* `two_level_mean`: `e^{−βε}/(1 + e^{−βε}) = 1/(e^{βε} + 1)` (microcanonical and canonical
  occupations agree); `two_level_mean_deriv`: `d/dβ [ε/(e^{βε}+1)] = −ε² e^{βε}/(e^{βε}+1)²`,
  i.e. the variance `ε² q(1 − q)` with `q = 1/(e^{βε}+1)` (`binomial_variance_form`).
* `ideal_gas_width_sq`: `(3/2 N k²T²)/(3/2 N k T)² = 2/(3N)`.
* `mixed_purity_lt_one`: `p² + (1 − p)² < 1` for `0 < p < 1`; `pure_is_projector`: the
  matrix `[[p, q], [q, 1 − p]]` with `q² = p(1 − p)` squares to itself.
* `gibbs_log_identity`: `ln 16 − ln 6 = ln(16/6)`; `choose_4_2`: `C(4, 2) = 6`;
  `finite_difference_logs`: `ln 6 − ln 4 = ln 1.5`.

Numbers:
* `thermal_amplitude`: `√(4.14·10⁻²¹/(10⁻³·100)) ∈ (2.03, 2.04)·10⁻¹⁰ m`;
* `gibbs_paradox_entropy`: `2 R ln 2 ∈ (11.52, 11.53)` J/K (R from the exact SI constants);
* `spin_sigma_x`: `2√(0.8·0.2) = 0.8`; `mixed_purity_value`: `0.8² + 0.2² = 0.68`;
* `widths`: `√(2/30) ∈ (0.258, 0.259)`, `√(2/3000) ∈ (0.0258, 0.0259)`,
  `√(2/(3 N_A)) ∈ (1.05, 1.06)·10⁻¹²`, `√(0.75/25) ∈ (0.173, 0.174)`.

No experimental axiom: the article's numbers are worked examples of the formalism.
Not checked here: the Gaussian integral for `⟨x²⟩_T`, Stirling's formula, the
saddle-point Legendre argument, `½ ln(π N_A) ≈ 28` and the ratio `ln 4/ln 1.5 ≈ 3.4`.
-/

namespace WikiPhysics.StatisticalEnsemble

noncomputable section

theorem stationary_fH (Hq Hp fH' : ℝ) : Hq * (fH' * Hp) - Hp * (fH' * Hq) = 0 := by ring

theorem oscillator_time_average (m ω A E : ℝ) (hm : 0 < m) (hω : 0 < ω)
    (hE : E = 1 / 2 * m * ω ^ 2 * A ^ 2) : A ^ 2 / 2 = E / (m * ω ^ 2) := by
  have h1 : m ≠ 0 := hm.ne'
  have h2 : ω ≠ 0 := hω.ne'
  rw [hE]; first | (field_simp; ring) | field_simp

theorem neg_xlogx_deriv (p : ℝ) (hp : 0 < p) :
    HasDerivAt (fun x => -(x * Real.log x)) (-Real.log p - 1) p := by
  have h := ((hasDerivAt_id p).mul (Real.hasDerivAt_log hp.ne')).neg
  exact h.congr_deriv (by rw [show id p * p⁻¹ = (1 : ℝ) from by simp [hp.ne']]; ring)

theorem lagrange_solution (p α β E : ℝ) (hp : 0 < p)
    (h : -Real.log p - 1 - α - β * E = 0) : p = Real.exp (-1 - α - β * E) := by
  have : Real.log p = -1 - α - β * E := by linarith
  rw [← this, Real.exp_log hp]

theorem two_level_mean (β ε : ℝ) :
    Real.exp (-(β * ε)) / (1 + Real.exp (-(β * ε))) = 1 / (Real.exp (β * ε) + 1) := by
  have h1 : 0 < Real.exp (β * ε) := Real.exp_pos _
  have h2 : Real.exp (-(β * ε)) = 1 / Real.exp (β * ε) := by rw [Real.exp_neg]; ring
  rw [h2]
  have h3 : Real.exp (β * ε) + 1 ≠ 0 := by linarith
  have h4 : Real.exp (β * ε) ≠ 0 := h1.ne'
  first | (field_simp; ring) | field_simp

theorem two_level_mean_deriv (β ε : ℝ) :
    HasDerivAt (fun b => ε * (Real.exp (b * ε) + 1)⁻¹)
      (-(ε ^ 2 * Real.exp (β * ε) / (Real.exp (β * ε) + 1) ^ 2)) β := by
  have hpos : Real.exp (β * ε) + 1 ≠ 0 := by have := Real.exp_pos (β * ε); linarith
  have h1 : HasDerivAt (fun b => Real.exp (b * ε) + 1) (Real.exp (β * ε) * ε) β := by
    have := (((hasDerivAt_id β).mul_const ε).exp).add_const 1
    simpa using this
  have h2 := (h1.inv hpos).const_mul ε
  exact h2.congr_deriv (by ring)

theorem binomial_variance_form (x : ℝ) (hx : 0 < x) :
    1 / (x + 1) * (1 - 1 / (x + 1)) = x / (x + 1) ^ 2 := by
  have : x + 1 ≠ 0 := by linarith
  first | (field_simp; ring) | field_simp

theorem ideal_gas_width_sq (N k T : ℝ) (hN : 0 < N) (hk : 0 < k) (hT : 0 < T) :
    (3 / 2 * N * k ^ 2 * T ^ 2) / (3 / 2 * N * k * T) ^ 2 = 2 / (3 * N) := by
  have h1 : N ≠ 0 := hN.ne'
  have h2 : k ≠ 0 := hk.ne'
  have h3 : T ≠ 0 := hT.ne'
  first | (field_simp; ring) | field_simp

theorem mixed_purity_lt_one (p : ℝ) (h0 : 0 < p) (h1 : p < 1) : p ^ 2 + (1 - p) ^ 2 < 1 := by
  nlinarith

theorem pure_is_projector (p q : ℝ) (hq : q ^ 2 = p * (1 - p)) :
    p * p + q * q = p ∧ p * q + q * (1 - p) = q ∧ q * q + (1 - p) * (1 - p) = 1 - p := by
  exact ⟨by linear_combination hq, by ring, by linear_combination hq⟩

theorem gibbs_log_identity : Real.log 16 - Real.log 6 = Real.log (16 / 6) := by
  rw [Real.log_div (by norm_num : (16:ℝ) ≠ 0) (by norm_num : (6:ℝ) ≠ 0)]

theorem choose_4_2 : Nat.choose 4 2 = 6 := by decide

theorem finite_difference_logs : Real.log 6 - Real.log 4 = Real.log 1.5 := by
  rw [← Real.log_div (by norm_num : (6:ℝ) ≠ 0) (by norm_num : (4:ℝ) ≠ 0)]; norm_num

/-! ## Numbers -/

theorem thermal_amplitude :
    2.03e-10 < Real.sqrt (4.14e-21 / (1e-3 * 100)) ∧
      Real.sqrt (4.14e-21 / (1e-3 * 100)) < 2.04e-10 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem gibbs_paradox_entropy : 11.52 < 2 * R * Real.log 2 ∧ 2 * R * Real.log 2 < 11.53 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have hR : R = 1.380649e-23 * 6.02214076e23 := rfl
  rw [hR]
  constructor <;> nlinarith

theorem spin_sigma_x : 2 * Real.sqrt (0.8 * 0.2) = (0.8 : ℝ) := by
  have : (0.8 : ℝ) * 0.2 = 0.4 ^ 2 := by norm_num
  rw [this, Real.sqrt_sq (by norm_num)]; norm_num

theorem mixed_purity_value : (0.8 : ℝ) ^ 2 + 0.2 ^ 2 = 0.68 := by norm_num

theorem widths :
    (0.258 < Real.sqrt (2 / 30) ∧ Real.sqrt (2 / 30) < 0.259) ∧
    (0.0258 < Real.sqrt (2 / 3000) ∧ Real.sqrt (2 / 3000) < 0.0259) ∧
    (1.05e-12 < Real.sqrt (2 / (3 * 6.02214076e23)) ∧
      Real.sqrt (2 / (3 * 6.02214076e23)) < 1.06e-12) ∧
    (0.173 < Real.sqrt (0.75 / 25) ∧ Real.sqrt (0.75 / 25) < 0.174) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals first
    | (rw [Real.lt_sqrt (by norm_num)]; norm_num)
    | (rw [Real.sqrt_lt' (by norm_num)]; norm_num)

end

end WikiPhysics.StatisticalEnsemble
