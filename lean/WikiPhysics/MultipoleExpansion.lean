import Mathlib

/-!
# Multipole expansion — פיתוח רב-קטבי

* `legendre_third_order`: (1 + P₁t + P₂t² + P₃t³)²(1 - 2xt + t²) - 1 is t⁴ times an explicit polynomial,
  so the Legendre series is the square-root series to third order.
* `dipole_exact`, `dipole_partial_sums`: the hand example at r = 5; `axis_error`: on the axis the remainder
  after the dipole and octupole terms is 2/(r⁴(r²-1)); `quadrupole_example`.
* `dipole_shift`, `centre_of_mass`.
* `homogeneous_J2`: a uniform ellipsoid has J₂ = e²/5; `homogeneous_excluded`: with e² = 0.00669438 this
  value lies outside the measured bar.
* `station_precession`: the measured J₂ gives a nodal rate of 4.9 to 5.1 degrees per day.
* `water_pair`, `truncation`.

Experimental axiom: J₂ of the Earth, 1.0826359e-3 ± 1e-10 (zero-tide value and uncertainty of the
IERS Conventions 2003, looked up). The orbit data (cos 51.6° ≈ 0.6211) are inputs.
Not proved: convergence of the full series, the formula for the nodal precession.
* `quadrupole_matrix`: a²P₂ equals half of r̂·(3aa − a²1)·r̂ for a unit vector r̂; `quadrupole_traceless`.
* `off_axis`: squared bounds for 1/√21 and 1/√31 and the partial sum 0.0386 at 60°.
* `lunar_tide`: 0.53 to 0.54 m; `water_field`; `aligned_dipoles`; `gamma_factor`.
-/

namespace WikiPhysics.MultipoleExpansion

noncomputable section

def P2 (x : ℝ) : ℝ := (3 * x ^ 2 - 1) / 2
def P3 (x : ℝ) : ℝ := (5 * x ^ 3 - 3 * x) / 2

/-- the partial sum to third order squares to 1/(1 - 2xt + t²) up to t⁴ -/
theorem legendre_third_order (x t : ℝ) : ∃ g : ℝ,
    (1 + x * t + P2 x * t ^ 2 + P3 x * t ^ 3) ^ 2 * (1 - 2 * x * t + t ^ 2) - 1 = t ^ 4 * g := by
  refine ⟨(P2 x ^ 2 + 2 * x * P3 x) + (2 * P2 x * P3 x) * t + P3 x ^ 2 * t ^ 2
    - 2 * x * ((2 * P3 x + 2 * x * P2 x) + (P2 x ^ 2 + 2 * x * P3 x) * t
      + (2 * P2 x * P3 x) * t ^ 2 + P3 x ^ 2 * t ^ 3)
    + ((2 * P2 x + x ^ 2) + (2 * P3 x + 2 * x * P2 x) * t + (P2 x ^ 2 + 2 * x * P3 x) * t ^ 2
      + (2 * P2 x * P3 x) * t ^ 3 + P3 x ^ 2 * t ^ 4), ?_⟩
  unfold P2 P3
  ring

theorem dipole_exact : (1 : ℝ) / (5 - 1) - 1 / (5 + 1) = 1 / 12 := by norm_num

theorem dipole_partial_sums : (2 : ℝ) / 5 ^ 2 = 0.08 ∧ (2 : ℝ) / 5 ^ 2 + 2 / 5 ^ 4 = 0.0832 ∧
    (2 : ℝ) / 5 ^ 2 + 2 / 5 ^ 4 + 2 / 5 ^ 6 = 0.083328 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem axis_error (r : ℝ) (h : 1 < r) :
    1 / (r - 1) - 1 / (r + 1) - (2 / r ^ 2 + 2 / r ^ 4) = 2 / (r ^ 4 * (r ^ 2 - 1)) := by
  have h1 : r - 1 ≠ 0 := by linarith
  have h2 : r + 1 ≠ 0 := by linarith
  have h3 : r ≠ 0 := by linarith
  have e : r ^ 2 - 1 = (r - 1) * (r + 1) := by ring
  rw [e]
  field_simp
  ring

theorem quadrupole_example : (1 : ℝ) / 4 - 2 / 5 + 1 / 6 = 1 / 60 ∧ (2 : ℝ) / 5 ^ 3 = 0.016 := by
  constructor <;> norm_num

theorem dipole_shift (q1 q2 a1 a2 d : ℝ) :
    q1 * (a1 - d) + q2 * (a2 - d) = (q1 * a1 + q2 * a2) - (q1 + q2) * d := by ring

theorem centre_of_mass (q1 q2 a1 a2 : ℝ) (h : q1 + q2 ≠ 0) :
    q1 * (a1 - (q1 * a1 + q2 * a2) / (q1 + q2)) + q2 * (a2 - (q1 * a1 + q2 * a2) / (q1 + q2)) = 0 := by
  rw [dipole_shift, mul_div_cancel₀ _ h, sub_self]

theorem homogeneous_J2 (M R b : ℝ) (hM : M ≠ 0) (hR : R ≠ 0) :
    (2 / 5 * M * R ^ 2 - 1 / 5 * M * (R ^ 2 + b ^ 2)) / (M * R ^ 2)
      = (R ^ 2 - b ^ 2) / R ^ 2 / 5 := by
  field_simp
  ring

axiom J2 : ℝ
/-- quadrupole coefficient of the Earth; published bar -/
axiom J2_bar : |J2 - 1.0826359e-3| ≤ 1e-10

theorem homogeneous_excluded : J2 ≠ 0.00669438 / 5 := by
  intro h
  have b := abs_le.mp J2_bar
  rw [h] at b
  have := b.2
  norm_num at this

/-- nodal precession of the space station in degrees per day -/
def nodeRate (j : ℝ) : ℝ := 3 / 2 * j * (6378 / 6778) ^ 2 * (15.56 * 360) * 0.6211

theorem station_precession : (4.9 : ℝ) < nodeRate J2 ∧ nodeRate J2 < (5.1 : ℝ) := by
  have b := abs_le.mp J2_bar
  have l : (1.0825e-3 : ℝ) ≤ J2 := by linarith [b.1]
  have u : J2 ≤ (1.0828e-3 : ℝ) := by linarith [b.2]
  unfold nodeRate
  constructor <;> norm_num <;> linarith

theorem water_pair : (2.7e-20 : ℝ) < 2 * (6.17e-30) ^ 2 * 8.98755e9 / (2.9e-10) ^ 3 ∧
    (2 : ℝ) * (6.17e-30) ^ 2 * 8.98755e9 / (2.9e-10) ^ 3 < 2.9e-20 := by constructor <;> norm_num

theorem truncation : ((1 : ℝ) / 2) ^ 11 / (1 - 1 / 2) = 1 / 1024 := by norm_num

theorem quadrupole_matrix (a1 a2 a3 x y z : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    (3 * (a1 * x + a2 * y + a3 * z) ^ 2 - (a1 ^ 2 + a2 ^ 2 + a3 ^ 2)) / 2 =
      1 / 2 * ((3 * a1 ^ 2 - (a1 ^ 2 + a2 ^ 2 + a3 ^ 2)) * x ^ 2 + (3 * a2 ^ 2 - (a1 ^ 2 + a2 ^ 2 + a3 ^ 2)) * y ^ 2
        + (3 * a3 ^ 2 - (a1 ^ 2 + a2 ^ 2 + a3 ^ 2)) * z ^ 2
        + 6 * a1 * a2 * x * y + 6 * a1 * a3 * x * z + 6 * a2 * a3 * y * z) := by
  linear_combination (-(a1 ^ 2 + a2 ^ 2 + a3 ^ 2) / 2 * (-1)) * h

theorem quadrupole_traceless (a1 a2 a3 : ℝ) :
    (3 * a1 ^ 2 - (a1 ^ 2 + a2 ^ 2 + a3 ^ 2)) + (3 * a2 ^ 2 - (a1 ^ 2 + a2 ^ 2 + a3 ^ 2))
      + (3 * a3 ^ 2 - (a1 ^ 2 + a2 ^ 2 + a3 ^ 2)) = 0 := by ring

theorem off_axis : (0.21821 : ℝ) ^ 2 < 1 / 21 ∧ 1 / 21 < (0.21823 : ℝ) ^ 2 ∧
    (0.17960 : ℝ) ^ 2 < 1 / 31 ∧ 1 / 31 < (0.17961 : ℝ) ^ 2 ∧
    (2 * (1 / 2) / 25 + 2 * P3 (1 / 2) / 625 : ℝ) = 0.0386 := by
  unfold P3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

theorem lunar_tide : (0.53 : ℝ) < 3 / 2 * 0.0123 * (6371 / 384400) ^ 3 * 6.371e6 ∧
    3 / 2 * 0.0123 * (6371 / 384400) ^ 3 * 6.371e6 < (0.54 : ℝ) := by constructor <;> norm_num

theorem water_field : |(2 * 6.17e-30 * 8.98755e9 / (1e-9) ^ 3 : ℝ) - 1.11e8| < 1e6 := by
  rw [abs_lt]; constructor <;> norm_num

theorem aligned_dipoles (k p r : ℝ) : -p * (k * (3 * p - p) / r ^ 3) = -(2 * k * p ^ 2 / r ^ 3) := by ring

theorem gamma_factor : (6e-4 : ℝ) < (2 * 3.1416 * 5 / 1240) ^ 2 ∧ (2 * 3.1416 * 5 / 1240 : ℝ) ^ 2 < 6.5e-4 := by
  constructor <;> norm_num

end

end WikiPhysics.MultipoleExpansion
