import WikiPhysics.Basic

/-!
# Optical cavity — מהוד אופטי

* `airy`: |1 − R e^{iφ}|² = (1 − R)² + 4R sin²(φ/2), in components; `off_resonance`: T for R = 0.99 between resonances.
* `round_trip_trace`: the trace of M₁ P M₂ P equals 4 g₁ g₂ − 2; `round_trip_det`: its determinant is 1;
  `stability`: |tr| ≤ 2 ⇔ 0 ≤ g₁ g₂ ≤ 1.
* `mode_matching`: R(L) = L + z₀²/L ⇔ z₀² = L(R − L); `waist_*`, `fsr`, `finesse`, `linewidth_agreement`: worked numbers.

No experimental axiom: the quantities are design formulas, and the numbers are examples.
**Not checked:** that |tr| ≤ 2 is equivalent to bounded ray powers, the Gaussian beam solution of the paraxial equation, the laser threshold.

Also: `unstable_trace`, `gouy_cos_sq` (cos² of the Gouy phase equals g₂ for a flat-curved cavity), `symmetric_test`.
-/

namespace WikiPhysics.OpticalCavity

open Matrix

noncomputable section

theorem airy (R φ : ℝ) : (1 - R * Real.cos φ) ^ 2 + (R * Real.sin φ) ^ 2 = (1 - R) ^ 2 + 4 * R * Real.sin (φ / 2) ^ 2 := by
  have h1 : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
    have h := Real.cos_two_mul (φ / 2)
    have h2 := Real.sin_sq_add_cos_sq (φ / 2)
    rw [show 2 * (φ / 2) = φ by ring] at h
    linarith
  have h3 := Real.sin_sq_add_cos_sq φ
  have h4 : (1 - R * Real.cos φ) ^ 2 + (R * Real.sin φ) ^ 2 = 1 - 2 * R * Real.cos φ + R ^ 2 := by
    linear_combination R ^ 2 * h3
  rw [h4, h1]; ring

theorem off_resonance : 1 + 4 * 0.99 / (1 - 0.99) ^ 2 * 1 = (39601 : ℝ) := by norm_num

/-- free propagation over L -/
def P (L : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, L; 0, 1]
/-- mirror with focusing power 2/R written as a -/
def M (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; -a, 1]

/-- with a_i = 2/R_i and g_i = 1 − L a_i / 2 -/
theorem round_trip_trace (L a b : ℝ) :
    Matrix.trace (M a * P L * M b * P L) = 4 * (1 - L * a / 2) * (1 - L * b / 2) - 2 := by
  simp [M, P, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem round_trip_det (L a b : ℝ) : Matrix.det (M a * P L * M b * P L) = 1 := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
  simp [M, P, Matrix.det_fin_two]

theorem stability (g : ℝ) : |4 * g - 2| ≤ 2 ↔ 0 ≤ g ∧ g ≤ 1 := by
  rw [abs_le]
  constructor
  · intro h; constructor <;> linarith [h.1, h.2]
  · intro h; constructor <;> linarith [h.1, h.2]

theorem examples : (1 : ℚ) * (1 - 30 / 45) = 1 / 3 ∧ (1 : ℚ) * (1 - 50 / 45) < 0 := by norm_num

theorem mode_matching (L R z2 : ℝ) (hL : L ≠ 0) : R = L + z2 / L ↔ z2 = L * (R - L) := by
  constructor
  · intro h; rw [h]; first | (field_simp; done) | (field_simp; ring)
  · intro h; rw [h]; first | (field_simp; done) | (field_simp; ring)

theorem fsr : |c / (2 * 0.3) / 1e6 - 499.65| < 0.01 := by
  unfold c; rw [abs_lt]; constructor <;> norm_num

theorem sqrt99 : (0.99498 : ℝ) < Real.sqrt 0.99 ∧ Real.sqrt 0.99 < 0.99499 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem finesse : |Real.pi * Real.sqrt 0.99 / (1 - 0.99) - 312.6| < 0.1 := by
  obtain ⟨a, b⟩ := sqrt99
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have l : (3.1415 : ℝ) * 0.99498 < Real.pi * Real.sqrt 0.99 := by nlinarith
  have u : Real.pi * Real.sqrt 0.99 < (3.1416 : ℝ) * 0.99499 := by nlinarith
  have e : Real.pi * Real.sqrt 0.99 / (1 - 0.99) = Real.pi * Real.sqrt 0.99 * 100 := by
    rw [div_eq_iff (by norm_num)]; ring
  rw [e, abs_lt]; constructor <;> linarith

/-- the two expressions for the linewidth, (c/2L)(1−R)/(π√R) and c(1−R)/(2πL), differ by the factor √R -/
theorem linewidth_agreement (cc L R : ℝ) (hL : L ≠ 0) (hR : 0 < R) :
    cc / (2 * L) / (Real.pi * Real.sqrt R / (1 - R)) * Real.sqrt R = 1 / (2 * Real.pi * (L / (cc * (1 - R)))) := by
  have hs : Real.sqrt R ≠ 0 := (Real.sqrt_pos.mpr hR).ne'
  have hp := Real.pi_ne_zero
  by_cases h1 : 1 - R = 0
  · rw [h1]; simp
  by_cases h2 : cc = 0
  · rw [h2]; simp
  first | (field_simp; done) | (field_simp; ring)

theorem waist_ratio : 1 + 0.3 ^ 2 / (0.3 * (0.45 - 0.3)) = (3 : ℝ) := by norm_num

/-- the unstable example: L = 0.5, R = 0.45, flat second mirror -/
theorem unstable_trace : 4 * (1 : ℚ) * (1 - 0.5 / 0.45) - 2 = -(22 / 9) := by norm_num

/-- cos² of the Gouy phase of a flat-curved cavity equals g₂: 1/(1 + L²/z₀²) with z₀² = L(R − L) -/
theorem gouy_cos_sq (L R : ℝ) (hL : L ≠ 0) (hR : R ≠ 0) (h : R - L ≠ 0) :
    1 / (1 + L ^ 2 / (L * (R - L))) = 1 - L / R := by
  have e : 1 + L ^ 2 / (L * (R - L)) = R / (R - L) := by
    first | (field_simp; done) | (field_simp; ring1)
  rw [e, one_div_div]
  first | (field_simp; done) | (field_simp; ring1)

/-- symmetric cavity: |1 − L/R| ≤ 1 ⇔ L ≤ 2R (the geometric test) -/
theorem symmetric_test (L R : ℝ) (hL : 0 < L) (hR : 0 < R) : |1 - L / R| ≤ 1 ↔ L ≤ 2 * R := by
  have h0 : 0 < L / R := div_pos hL hR
  rw [abs_le]
  constructor
  · intro h
    have : L / R ≤ 2 := by linarith [h.1]
    exact (div_le_iff₀ hR).mp this
  · intro h
    have : L / R ≤ 2 := (div_le_iff₀ hR).mpr h
    constructor <;> linarith

end

end WikiPhysics.OpticalCavity
