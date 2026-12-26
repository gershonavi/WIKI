import WikiPhysics.Basic

/-!
# Quantum criticality (קריטיות קוונטית)

Experimental axiom: the ratio of the two lowest resonances in CoNb₂O₆ near its
transverse-field critical point (Coldea et al., Science 2010), `m₂/m₁ ≈ 1.6`,
with **our** bar `[1.57, 1.65]`.

Theory: Zamolodchikov's E₈ prediction `m₂/m₁ = 2 cos(π/5) = (1 + √5)/2`;
`e8_within_error_bar` shows it lies inside the bar.

Further checks (transverse-field Ising chain):
* `gap_at_k0`: `√(J² + h² − 2Jh) = |J − h|`;
* `critical_dispersion`: at `h = J`, `J² + J² − 2J² cos k = 4J² sin²(k/2)`;
* `ground_energy_bound`: `−4/π ∈ (−1.2733, −1.2731)`.
-/

namespace WikiPhysics.QuantumCriticality

axiom ratioMeas : ℝ
axiom ratioMeas_bounds : 1.57 ≤ ratioMeas ∧ ratioMeas ≤ 1.65

theorem golden_bounds : 1.618 < (1 + Real.sqrt 5) / 2 ∧ (1 + Real.sqrt 5) / 2 < 1.6181 := by
  have h1 : (2.236 : ℝ) < Real.sqrt 5 := by
    rw [show (2.236 : ℝ) = Real.sqrt (2.236 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : Real.sqrt 5 < 2.2362 := by
    rw [show (2.2362 : ℝ) = Real.sqrt (2.2362 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor <;> linarith

theorem e8_ratio : 2 * Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 2 := by
  rw [Real.cos_pi_div_five]; ring

theorem e8_within_error_bar : |2 * Real.cos (Real.pi / 5) - ratioMeas| ≤ 0.05 := by
  rw [e8_ratio]
  have := golden_bounds; have := ratioMeas_bounds
  rw [abs_le]; constructor <;> linarith

theorem gap_at_k0 (J h : ℝ) : Real.sqrt (J ^ 2 + h ^ 2 - 2 * J * h) = |J - h| := by
  rw [show J ^ 2 + h ^ 2 - 2 * J * h = (J - h) ^ 2 by ring, Real.sqrt_sq_eq_abs]

theorem critical_dispersion (J k : ℝ) :
    J ^ 2 + J ^ 2 - 2 * J * J * Real.cos k = 4 * J ^ 2 * Real.sin (k / 2) ^ 2 := by
  have : Real.cos k = 1 - 2 * Real.sin (k / 2) ^ 2 := by
    rw [show k = 2 * (k / 2) by ring, Real.cos_two_mul, Real.cos_sq']; ring_nf
  rw [this]; ring

theorem ground_energy_bound : -1.2733 < -4 / Real.pi ∧ -4 / Real.pi < -1.2731 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : 0 < Real.pi := Real.pi_pos
  rw [show -4 / Real.pi = -(4 / Real.pi) by ring]
  constructor
  · have : 4 / Real.pi < 1.2733 := by rw [div_lt_iff₀ hp]; nlinarith
    linarith
  · have : 1.2731 < 4 / Real.pi := by rw [lt_div_iff₀ hp]; nlinarith
    linarith

end WikiPhysics.QuantumCriticality
