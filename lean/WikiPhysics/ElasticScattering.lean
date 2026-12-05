import WikiPhysics.Basic

/-!
# Elastic scattering

Checks for the Hebrew article "פיזור אלסטי":

* the one-dimensional elastic collision: the final velocities conserve momentum and kinetic
  energy, and the projectile keeps the fraction `((A-1)/(A+1))²` of its energy;
* the general formula `E'/E = (A² + 2A cos θ + 1)/(A+1)²` at its two ends;
* momentum transfer `|k - k'|² = 2k²(1 - cos θ) = 4k² sin²(θ/2)`;
* Rutherford: `(b/sin θ)|db/dθ| = (d/4)²/sin⁴(θ/2)` for `b = (d/2) cot(θ/2)`;
* the Thomson cross section `σ_T = (8π/3) r_e² ≈ 6.65·10⁻²⁹ m²` (with `r_e` as a measured axiom);
* Rayleigh: blue light (450 nm) scatters 5.8–5.9 times more than red (700 nm);
* neutron moderation in hydrogen: `ln(2 MeV / 0.025 eV)` lies between 18 and 18.3 collisions.
-/

namespace WikiPhysics.ElasticScattering

open WikiPhysics

/-- 1D elastic collision of `m₁` (speed `v`) with `m₂` at rest. -/
theorem collision_1d (m₁ m₂ v : ℝ) (h : 0 < m₁ + m₂) :
    let v₁ := (m₁ - m₂) / (m₁ + m₂) * v
    let v₂ := 2 * m₁ / (m₁ + m₂) * v
    m₁ * v₁ + m₂ * v₂ = m₁ * v ∧ m₁ * v₁ ^ 2 + m₂ * v₂ ^ 2 = m₁ * v ^ 2 := by
  intro v₁ v₂
  simp only [v₁, v₂]
  constructor <;> field_simp <;> ring

/-- Energy kept by the projectile in a head-on collision, `A = m₂/m₁`. -/
theorem kept_fraction (A : ℝ) (hA : 0 < A) :
    ((1 - A) / (1 + A)) ^ 2 = ((A - 1) / (A + 1)) ^ 2 := by
  have h1 : (0 : ℝ) < 1 + A := by linarith
  rw [div_pow, div_pow]
  congr 1 <;> ring

/-- The general formula: forward scattering keeps everything, backward scattering keeps `α`. -/
theorem general_ends (A : ℝ) (hA : 0 < A) :
    (A ^ 2 + 2 * A * 1 + 1) / (A + 1) ^ 2 = 1 ∧
      (A ^ 2 + 2 * A * (-1) + 1) / (A + 1) ^ 2 = ((A - 1) / (A + 1)) ^ 2 := by
  have h1 : (A + 1) ^ 2 ≠ 0 := (pow_pos (by linarith) 2).ne'
  constructor
  · rw [div_eq_one_iff_eq h1]; ring
  · rw [div_pow]; congr 1; ring

/-- Hydrogen stops a neutron in one head-on collision; carbon leaves `(11/13)² = 121/169`. -/
theorem examples : ((1 - 1 : ℝ) / (1 + 1)) ^ 2 = 0 ∧ ((12 - 1 : ℝ) / (12 + 1)) ^ 2 = 121 / 169 := by
  constructor <;> norm_num

/-- Momentum transfer for elastic scattering (`|k'| = |k|`). -/
theorem momentum_transfer (k θ : ℝ) :
    2 * k ^ 2 * (1 - Real.cos θ) = 4 * k ^ 2 * Real.sin (θ / 2) ^ 2 := by
  have h := Real.cos_two_mul (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h
  have h2 := Real.sin_sq_add_cos_sq (θ / 2)
  linear_combination (-2 * k ^ 2) * h + (-4 * k ^ 2) * h2

/-- Rutherford: with `s = sin(θ/2)`, `c = cos(θ/2)`, `b = (d/2)(c/s)`, `|db/dθ| = (d/4)/s²`
and `sin θ = 2sc`, the cross section `(b / sin θ)|db/dθ|` is `(d/4)²/s⁴`. -/
theorem rutherford (d s c : ℝ) (hs : s ≠ 0) (hc : c ≠ 0) :
    (d / 2 * (c / s)) / (2 * s * c) * (d / 4 / s ^ 2) = (d / 4) ^ 2 / s ^ 4 := by
  field_simp <;> ring

/-- Classical electron radius (m), CODATA. -/
axiom r_e : ℝ
axiom r_e_bar : (pm 2.8179403205e-15 1.3e-24).mem r_e

/-- Thomson cross section `σ_T = (8π/3) r_e²` is between `6.65` and `6.66 × 10⁻²⁹` m². -/
theorem thomson :
    (6.65e-29 : ℝ) < 8 * Real.pi / 3 * r_e ^ 2 ∧ 8 * Real.pi / 3 * r_e ^ 2 < (6.66e-29 : ℝ) := by
  obtain ⟨h1, h2⟩ := r_e_bar
  simp only [pm] at h1 h2
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hr : 0 < r_e := by linarith
  have q1 : (2.8179403205e-15 - 1.3e-24 : ℝ) ^ 2 ≤ r_e ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
  have q2 : r_e ^ 2 ≤ (2.8179403205e-15 + 1.3e-24 : ℝ) ^ 2 := pow_le_pow_left₀ hr.le h2 2
  have l : (3.1415 : ℝ) * (2.8179403205e-15 - 1.3e-24) ^ 2 ≤ Real.pi * r_e ^ 2 :=
    mul_le_mul p1.le q1 (by positivity) Real.pi_pos.le
  have u : Real.pi * r_e ^ 2 ≤ (3.1416 : ℝ) * (2.8179403205e-15 + 1.3e-24) ^ 2 :=
    mul_le_mul p2.le q2 (by positivity) (by norm_num)
  have e : 8 * Real.pi / 3 * r_e ^ 2 = 8 / 3 * (Real.pi * r_e ^ 2) := by ring
  rw [e]
  constructor
  · have : (6.65e-29 : ℝ) < 8 / 3 * ((3.1415 : ℝ) * (2.8179403205e-15 - 1.3e-24) ^ 2) := by norm_num
    linarith
  · have : 8 / 3 * ((3.1416 : ℝ) * (2.8179403205e-15 + 1.3e-24) ^ 2) < (6.66e-29 : ℝ) := by norm_num
    linarith

/-- Rayleigh `λ⁻⁴`: 450 nm against 700 nm. -/
theorem rayleigh_blue_red : (5.8 : ℝ) < (700 / 450) ^ 4 ∧ (700 / 450 : ℝ) ^ 4 < 5.9 := by
  constructor <;> norm_num

/-- `e¹⁸ < 8·10⁷ < e^18.3`, so `18 < ln(2 MeV/0.025 eV) < 18.3`: a neutron needs about 18
head-on-averaged collisions (`ξ = 1`) with hydrogen to become thermal. -/
theorem hydrogen_collisions : (18 : ℝ) < Real.log 8e7 ∧ Real.log 8e7 < 18.3 := by
  have e1 := Real.exp_one_lt_d9
  have e0 := Real.exp_one_gt_d9
  have h18 : Real.exp 18 = Real.exp 1 ^ 18 := by rw [← Real.exp_nat_mul]; norm_num
  have up : Real.exp 1 ^ 18 < (2.7182818286 : ℝ) ^ 18 :=
    pow_lt_pow_left₀ e1 (by positivity) (by norm_num)
  have lo : (2.7182818283 : ℝ) ^ 18 < Real.exp 1 ^ 18 :=
    pow_lt_pow_left₀ e0 (by norm_num) (by norm_num)
  have h03 : (1.3 : ℝ) ≤ Real.exp 0.3 := by
    have := Real.add_one_le_exp (0.3 : ℝ); linarith
  have hsplit : Real.exp 18.3 = Real.exp 18 * Real.exp 0.3 := by
    rw [← Real.exp_add]; norm_num
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num), h18]
    have : (2.7182818286 : ℝ) ^ 18 < 8e7 := by norm_num
    linarith
  · rw [Real.log_lt_iff_lt_exp (by norm_num), hsplit, h18]
    have hp : (0 : ℝ) < Real.exp 1 ^ 18 := by positivity
    have : (8e7 : ℝ) < (2.7182818283 : ℝ) ^ 18 * 1.3 := by norm_num
    have hm := mul_le_mul lo.le h03 (by norm_num) hp.le
    linarith

end WikiPhysics.ElasticScattering
