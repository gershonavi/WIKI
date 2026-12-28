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

Experimental axiom: J₂ of the Earth, 1.08263e-3 (from memory). The bar ± 1e-7 is ours and far wider
than the published uncertainty. The orbit data (cos 51.6° ≈ 0.6211) are inputs.
Not proved: convergence of the full series, the formula for the nodal precession.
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
/-- quadrupole coefficient of the Earth; our (wide) bar -/
axiom J2_bar : |J2 - 1.08263e-3| ≤ 1e-7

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

end

end WikiPhysics.MultipoleExpansion
