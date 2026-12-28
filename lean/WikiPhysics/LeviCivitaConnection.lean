import WikiPhysics.Basic

/-!
# Levi-Civita connection (קשר לוי-צ'יוויטה)

Exact statements:
* `uniqueness`: the two conditions determine the lowered symbols, `Γ_{i,jk} = ½(∂_j g_ik + ∂_k g_ij − ∂_i g_jk)`;
* `existence`: the symbols defined by this formula are symmetric and compatible with the metric;
* `constant_field_*`: in polar coordinates the covariant derivative of a constant vector field vanishes;
* `half_plane_*`: the semicircle solves the geodesic equations of the hyperbolic half plane, with unit speed
  (algebraic identities, with `x' = y²`, `y' = −xy`, `x² + y² = 1`);
* `conformal_polar`: the conformal formula with `φ = −ln r` gives the flat cylinder.

Experiment (axiom): `gyro`, geodetic drift of Gravity Probe B, `6601.8 ± 18.3` mas/yr (Everitt et al., PRL 106, 221101,
2011; published bar). `geodetic_within_error_bar`: `(3/2)(GM)^{3/2}/(c² r^{5/2})` with GM = 3.986004e14 and
r = 7027.4 km (orbit height 642 km, from memory) lies inside it.

Not checked: the derivation of the geodetic formula, the oblateness correction, the coordinate-free Koszul formula.
-/

namespace WikiPhysics.LeviCivitaConnection

noncomputable section

open Real

/-- `D j i k` stands for `∂_j g_{ik}`, `L i j k` for `Γ_{i,jk}` -/
theorem uniqueness {ι : Type*} (L D : ι → ι → ι → ℝ)
    (sym : ∀ i j k, L i j k = L i k j) (metric : ∀ j i k, D j i k = L i j k + L k j i) (i j k : ι) :
    L i j k = (D j i k + D k i j - D i j k) / 2 := by
  have h1 := metric j i k
  have h2 := metric k i j
  have h3 := metric i j k
  have s1 := sym k j i
  have s2 := sym j k i
  have s3 := sym i k j
  linarith

theorem existence {ι : Type*} (D : ι → ι → ι → ℝ) (dsym : ∀ j i k, D j i k = D j k i) :
    let L := fun i j k => (D j i k + D k i j - D i j k) / 2
    (∀ i j k, L i j k = L i k j) ∧ ∀ j i k, D j i k = L i j k + L k j i := by
  intro L
  constructor
  · intro i j k
    have := dsym i j k
    show (D j i k + D k i j - D i j k) / 2 = (D k i j + D j i k - D i k j) / 2
    linarith
  · intro j i k
    have a := dsym j i k
    have b := dsym i j k
    have c := dsym k i j
    show D j i k = (D j i k + D k i j - D i j k) / 2 + (D j k i + D i k j - D k j i) / 2
    linarith

theorem constant_field_r (r φ : ℝ) (hr : r ≠ 0) : -sin φ + (-r) * (-(sin φ / r)) = 0 := by
  field_simp
  try ring

theorem constant_field_phi (r φ : ℝ) (hr : r ≠ 0) : sin φ / r ^ 2 + 1 / r * (-(sin φ / r)) = 0 := by
  field_simp
  try ring

theorem half_plane_x (x y : ℝ) (hy : y ≠ 0) : 2 * y * (-(x * y)) = 2 * y ^ 2 * (-(x * y)) / y := by
  field_simp

/-- `y'' = −x'y − xy' = −y³ + x²y`, equal to `(y'² − x'²)/y` -/
theorem half_plane_y (x y : ℝ) (hy : y ≠ 0) :
    -(y ^ 2) * y - x * (-(x * y)) = ((-(x * y)) ^ 2 - (y ^ 2) ^ 2) / y := by
  field_simp
  try ring

theorem half_plane_speed (x y : ℝ) (hy : y ≠ 0) (h : x ^ 2 + y ^ 2 = 1) :
    ((y ^ 2) ^ 2 + (-(x * y)) ^ 2) / y ^ 2 = 1 := by
  have : (y ^ 2) ^ 2 + (-(x * y)) ^ 2 = y ^ 2 * (x ^ 2 + y ^ 2) := by ring
  rw [this, h]
  field_simp

theorem conformal_polar (r : ℝ) (hr : r ≠ 0) : -r - r ^ 2 * (-(1 / r)) = 0 ∧ 1 / r + -(1 / r) = 0 := by
  constructor
  · field_simp
    try ring
  · ring

theorem counting : 2 * (2 * 3 / 2) = 6 ∧ 4 * (4 * 5 / 2) = 40 := by norm_num

/-! ## Gravity Probe B -/

/-- mas per year -/
axiom gyro : ℝ
axiom gyro_bar : (pm 6601.8 18.3).mem gyro

/-- square of `(3/2)(GM)^{3/2}/(c² r^{5/2}) · year · (6.48e8/π)` -/
def driftSq : ℝ :=
  9 / 4 * 3.986004e14 ^ 3 / (299792458 ^ 4 * 7.0274e6 ^ 5) * 3.15576e7 ^ 2 * 6.48e8 ^ 2 / π ^ 2

theorem driftSq_bounds : (6603 : ℝ) ^ 2 < driftSq ∧ driftSq < (6605 : ℝ) ^ 2 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have s1 : (3.141592 : ℝ) ^ 2 < π ^ 2 := by nlinarith
  have s2 : π ^ 2 < (3.141593 : ℝ) ^ 2 := by nlinarith
  have h : (0 : ℝ) < π ^ 2 := by positivity
  unfold driftSq
  constructor
  · rw [lt_div_iff₀ h]
    refine lt_trans (mul_lt_mul_of_pos_left s2 (by norm_num)) ?_
    norm_num
  · rw [div_lt_iff₀ h]
    refine lt_trans ?_ (mul_lt_mul_of_pos_left s1 (by norm_num))
    norm_num

theorem geodetic_within_error_bar : (pm 6601.8 18.3).mem (√driftSq) := by
  obtain ⟨a, b⟩ := driftSq_bounds
  have l : (6603 : ℝ) < √driftSq := (Real.lt_sqrt (by norm_num)).mpr a
  have u : √driftSq < 6605 := (Real.sqrt_lt' (by norm_num)).mpr b
  constructor
  · show (6601.8 : ℝ) - 18.3 ≤ √driftSq
    linarith
  · show √driftSq ≤ (6601.8 : ℝ) + 18.3
    linarith

end

end WikiPhysics.LeviCivitaConnection
