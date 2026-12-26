import WikiPhysics.Basic

/-!
# Newton's law of universal gravitation (חוק הכבידה העולמי)

Checks of the worked examples of the article. Inputs `g = 9.81` (or `9.80665`) m/s²,
`R_E = 6.371 × 10⁶` m, `G = 6.6743 × 10⁻¹¹`, lunar mean distance `3.844 × 10⁸` m and
sidereal month `27.321661` d, `M_Moon/M_E = 0.0123` are our rounded inputs.

* **Kepler's third law** for a circular orbit: from `GM/r² = ω² r` and `ω = 2π/T` follows
  `T² = 4π² r³/(GM)` (symbolic).
* **Newton's Moon test**: the Moon's centripetal acceleration `4π² r/T²` is between
  `2.72 × 10⁻³` and `2.73 × 10⁻³` m/s²; `g (R_E/r)²` is between `2.69 × 10⁻³` and
  `2.70 × 10⁻³`; the two agree to within 1.5 %.
* **Mass of the Earth** `g R_E²/G` between `5.96 × 10²⁴` and `5.97 × 10²⁴` kg.
* **Inverse-square scaling**: doubling the distance divides the force by four (symbolic).

**Experimental axiom**: the geocentric gravitational constant `GM_E = 3.986004418 × 10¹⁴ m³/s²`
with its published bar `± 8 × 10⁵ m³/s²` (IERS value, quoted from memory). Kepler's third law
applied to the lunar orbit, corrected for the Moon's mass,
`4π² a³ / (T² (1 + m/M))`, gives about `3.975 × 10¹⁴`: we prove it is within 0.5 % of the
axiom (`kepler_moon_within_half_percent`), but it is far outside the tiny bar
(`kepler_moon_outside_error_bar`): solar perturbations of the lunar orbit and the use of the
mean distance limit this simple estimate.
-/

namespace WikiPhysics.UniversalGravitation

open WikiPhysics Real

theorem kepler_third (G M r T : ℝ) (hG : G ≠ 0) (hM : M ≠ 0) (hr : r ≠ 0) (hT : T ≠ 0)
    (h : G * M / r ^ 2 = (2 * π / T) ^ 2 * r) : T ^ 2 = 4 * π ^ 2 * r ^ 3 / (G * M) := by
  rw [eq_div_iff (mul_ne_zero hG hM)]
  rw [div_eq_iff (pow_ne_zero 2 hr)] at h
  rw [h]
  first | (field_simp; ring) | field_simp

theorem inverse_square (G m₁ m₂ r : ℝ) (hr : r ≠ 0) :
    G * m₁ * m₂ / (2 * r) ^ 2 = (G * m₁ * m₂ / r ^ 2) / 4 := by
  first | (field_simp; ring) | field_simp

noncomputable def moonAcc : ℝ := 4 * π ^ 2 * 3.844e8 / (27.321661 * 86400) ^ 2

theorem moonAcc_bounds : 2.72e-3 < moonAcc ∧ moonAcc < 2.73e-3 := by
  have p1 := pi_gt_d4; have p2 := pi_lt_d4
  have hk : moonAcc = π ^ 2 * (4 * 3.844e8 / (27.321661 * 86400) ^ 2) := by unfold moonAcc; ring
  have c1 : (2.759e-4 : ℝ) < 4 * 3.844e8 / (27.321661 * 86400) ^ 2 := by norm_num
  have c2 : (4 * 3.844e8 / (27.321661 * 86400) ^ 2 : ℝ) < 2.76e-4 := by norm_num
  have hs1 : (3.1415 : ℝ) ^ 2 < π ^ 2 := by nlinarith
  have hs2 : π ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
  rw [hk]
  generalize (4 * 3.844e8 / (27.321661 * 86400) ^ 2 : ℝ) = k at c1 c2 ⊢
  constructor
  · nlinarith
  · nlinarith

theorem moonAcc_tight : 2.7231e-3 < moonAcc ∧ moonAcc < 2.7235e-3 := by
  have p1 := pi_gt_d4; have p2 := pi_lt_d4
  have hk : moonAcc = π ^ 2 * (4 * 3.844e8 / (27.321661 * 86400) ^ 2) := by unfold moonAcc; ring
  have c1 : (2.7593e-4 : ℝ) < 4 * 3.844e8 / (27.321661 * 86400) ^ 2 := by norm_num
  have c2 : (4 * 3.844e8 / (27.321661 * 86400) ^ 2 : ℝ) < 2.7594e-4 := by norm_num
  have hs1 : (3.1415 : ℝ) ^ 2 < π ^ 2 := by nlinarith
  have hs2 : π ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
  rw [hk]
  generalize (4 * 3.844e8 / (27.321661 * 86400) ^ 2 : ℝ) = k at c1 c2 ⊢
  constructor <;> nlinarith

theorem surface_scaled : 2.69e-3 < (9.80665 : ℝ) * (6.371e6 / 3.844e8) ^ 2 ∧
    (9.80665 : ℝ) * (6.371e6 / 3.844e8) ^ 2 < 2.70e-3 := by
  constructor <;> norm_num

theorem moon_test : |moonAcc - (9.80665 : ℝ) * (6.371e6 / 3.844e8) ^ 2| < 0.015 * moonAcc := by
  obtain ⟨a1, a2⟩ := moonAcc_tight
  obtain ⟨b1, b2⟩ := surface_scaled
  rw [abs_lt]; constructor <;> linarith

theorem earth_mass : 5.96e24 < (9.81 : ℝ) * (6.371e6) ^ 2 / 6.6743e-11 ∧
    (9.81 : ℝ) * (6.371e6) ^ 2 / 6.6743e-11 < 5.97e24 := by
  constructor <;> norm_num

/-! ## GM of the Earth from the lunar orbit -/

noncomputable def gmKepler : ℝ := moonAcc * (3.844e8) ^ 2 / 1.0123

axiom GMearth : ℝ
/-- `3.986004418 × 10¹⁴ ± 8 × 10⁵` m³/s². -/
axiom GMearth_bar : (pm 3.986004418e14 8e5).mem GMearth

theorem gmKepler_bounds : 3.9748e14 < gmKepler ∧ gmKepler < 3.9755e14 := by
  obtain ⟨a1, a2⟩ := moonAcc_tight
  have hk : gmKepler = moonAcc * ((3.844e8 : ℝ) ^ 2 / 1.0123) := by unfold gmKepler; ring
  have c1 : (1.45967e17 : ℝ) < (3.844e8 : ℝ) ^ 2 / 1.0123 := by norm_num
  have c2 : (3.844e8 : ℝ) ^ 2 / 1.0123 < 1.45969e17 := by norm_num
  rw [hk]
  generalize ((3.844e8 : ℝ) ^ 2 / 1.0123) = K at c1 c2 ⊢
  constructor <;> nlinarith

theorem kepler_moon_within_half_percent : |gmKepler - GMearth| < 0.005 * GMearth := by
  obtain ⟨a1, a2⟩ := GMearth_bar
  obtain ⟨b1, b2⟩ := gmKepler_bounds
  rw [abs_lt]; constructor <;> linarith

theorem kepler_moon_outside_error_bar : ¬ (pm 3.986004418e14 8e5).mem gmKepler := by
  obtain ⟨b1, b2⟩ := gmKepler_bounds
  unfold pm Bar.mem; intro h; linarith [h.1]

end WikiPhysics.UniversalGravitation
