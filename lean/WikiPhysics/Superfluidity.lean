import WikiPhysics.Basic

/-!
# Superfluidity (על-נזילות)

Checks of the worked examples of the article.

* **Landau criterion**: for the Bogoliubov spectrum `E(p) = √((cp)² + (p²/2m)²)` we prove
  `E(p) ≥ c p` for all `p ≥ 0`, so `E(p)/p ≥ c` and the critical velocity is the sound speed;
  for free particles `E = p²/2m` the ratio `E/p = p/2m` drops below any `v > 0`, so `v_c = 0`.
* **Feynman rule**: `N κ = 2Ω · πR²` gives the areal density `N/(πR²) = 2Ω/κ` (symbolic).
* **Helium-3**: the circulation quantum of Cooper pairs `h/(2m₃)` with `m₃ = 3.0160293 u`
  (our rounded input) is between `6.61` and `6.62 × 10⁻⁸ m²/s`.
* **Rubidium-87 condensate** with `n = 10²⁰ m⁻³` and scattering length `a = 100 a₀`
  (our illustrative inputs): `c² = h² a n/(π m²)` gives `c` between 1.88 and 1.89 mm/s.
* **Ideal-gas BEC of ⁴He** at `ρ = 145 kg/m³` (our input): `T_c³ = h⁶ (n/ζ)²/(8π³ m³ k_B³)`
  with `ζ(3/2) ≈ 2.612` gives `T_c` between 3.1 and 3.2 K.
* **BKT universal jump** `σ_s/T_c = 2m²k_B/(πħ²) = 8π m² k_B/h²` for ⁴He: between 3.49 and
  3.50 × 10⁻⁸ kg m⁻² K⁻¹.

**No experimental axiom** here: the measured values of helium-4 (the circulation quantum of
Vinen's experiment, the lambda point) are checked in `SuperfluidHelium4`. The `ρ`, `n`, `a`
inputs above are illustrative, not measurements with bars.
-/

namespace WikiPhysics.Superfluidity

open WikiPhysics Real

theorem bogoliubov_above_sound (c p m : ℝ) (hc : 0 ≤ c) (hp : 0 ≤ p) :
    c * p ≤ Real.sqrt ((c * p) ^ 2 + (p ^ 2 / (2 * m)) ^ 2) := by
  calc c * p = Real.sqrt ((c * p) ^ 2) := (Real.sqrt_sq (mul_nonneg hc hp)).symm
    _ ≤ Real.sqrt ((c * p) ^ 2 + (p ^ 2 / (2 * m)) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (p ^ 2 / (2 * m))])

/-- free particles: at `p = m v` the ratio `E/p = p/(2m)` is `v/2 < v` -/
theorem free_particle_vc_zero (m v : ℝ) (hm : 0 < m) (hv : 0 < v) :
    (m * v) / (2 * m) < v := by
  rw [div_lt_iff₀ (by positivity)]; nlinarith

theorem feynman_rule (N κ Ω R : ℝ) (hκ : κ ≠ 0) (hR : R ≠ 0) (h : N * κ = 2 * Ω * (π * R ^ 2)) :
    N / (π * R ^ 2) = 2 * Ω / κ := by
  have hp : π ≠ 0 := Real.pi_ne_zero
  field_simp
  linarith [h]

/-- helium-3 pair circulation quantum -/
theorem kappa3 : (6.61e-8 : ℝ) < h / (2 * (3.0160293 * 1.66053906892e-27)) ∧
    h / (2 * (3.0160293 * 1.66053906892e-27)) < 6.62e-8 := by
  unfold h; constructor <;> norm_num

/-- Rb-87 mass, kg -/
noncomputable def mRb : ℝ := 86.909180527 * 1.66053906892e-27
/-- `c²` for `n = 10²⁰ m⁻³`, `a = 100 a₀ = 5.29177 nm` -/
noncomputable def c2 : ℝ := h ^ 2 * 5.29177e-9 * 1e20 / (π * mRb ^ 2)

theorem rb_sound : (1.88e-3 : ℝ) ^ 2 < c2 ∧ c2 < (1.89e-3) ^ 2 := by
  have p1 := pi_gt_d4; have p2 := pi_lt_d4
  unfold c2 mRb h
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-- helium-4 atomic mass, kg -/
noncomputable def m4 : ℝ := 4.002602 * 1.66053906892e-27
/-- number density at 145 kg/m³ -/
noncomputable def n4 : ℝ := 145 / m4
/-- `T_c³ · π³` of the ideal Bose gas -/
noncomputable def X : ℝ := h ^ 6 * (n4 / 2.612) ^ 2 / (8 * m4 ^ 3 * kB ^ 3)

theorem X_bounds : 950 < X ∧ X < 960 := by
  unfold X n4 m4 h kB; constructor <;> norm_num

theorem ideal_bec_He : (3.1 : ℝ) ^ 3 < X / π ^ 3 ∧ X / π ^ 3 < 3.2 ^ 3 := by
  obtain ⟨x1, x2⟩ := X_bounds
  have p1 := pi_gt_d4; have p2 := pi_lt_d4
  have hp3 : (3.1415 : ℝ) ^ 3 < π ^ 3 := by gcongr
  have hp3' : π ^ 3 < (3.1416 : ℝ) ^ 3 := by gcongr
  have hpos : 0 < π ^ 3 := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

/-- BKT universal jump, SI units -/
noncomputable def jump : ℝ := 8 * π * m4 ^ 2 * kB / h ^ 2

theorem bkt_jump : (3.49e-8 : ℝ) < jump ∧ jump < 3.50e-8 := by
  have p1 := pi_gt_d4; have p2 := pi_lt_d4
  unfold jump m4 kB h
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

end WikiPhysics.Superfluidity
