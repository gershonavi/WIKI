import WikiPhysics.Basic

/-!
# דינמיקת זורמים חישובית — stability and accuracy of simple schemes

* The central second difference `(f(x+h) − 2f(x) + f(x−h))/h²` is exact for quadratics.
* Heat equation, explicit (FTCS) scheme: amplification `g = 1 − 4r sin²(θ/2)`; `|g| ≤ 1` for all
  modes iff `r ≤ 1/2` (here: sufficiency, and failure of the shortest mode for `r > 1/2`).
* Advection, first-order upwind: `|g|² = 1 − 2ν(1−ν)(1 − cos θ)`, so it is stable for `0 ≤ ν ≤ 1`
  (the Courant–Friedrichs–Lewy condition).
* DNS cost: grid points `~ Re^{9/4}`; e.g. `Re = 10⁴` needs `10⁹` points (`(10⁴)⁹ = (10⁹)⁴`).
-/

namespace WikiPhysics.CFD
open WikiPhysics

/-- Central difference on a quadratic `a x² + b x + c` gives exactly `2a`. -/
theorem central_difference (a b c x h : ℝ) (hh : h ≠ 0) :
    ((a * (x + h) ^ 2 + b * (x + h) + c) - 2 * (a * x ^ 2 + b * x + c) +
      (a * (x - h) ^ 2 + b * (x - h) + c)) / h ^ 2 = 2 * a := by
  field_simp <;> ring

/-- FTCS: with `s = sin²(θ/2) ∈ [0, 1]` and `0 ≤ r ≤ 1/2`, `|1 − 4 r s| ≤ 1`. -/
theorem ftcs_stable (r s : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |1 - 4 * r * s| ≤ 1 := by
  rw [abs_le]; constructor <;> nlinarith

/-- …and for `r > 1/2` the shortest mode (`s = 1`) grows: `|1 − 4r| > 1`. -/
theorem ftcs_unstable (r : ℝ) (hr : 1 / 2 < r) : 1 < |1 - 4 * r * 1| := by
  rw [lt_abs]; right; linarith

/-- Upwind advection: `g = 1 − ν(1 − e^{−iθ})` has real part `1 − ν + ν cos θ` and imaginary part
`−ν sin θ`; its squared modulus is `1 − 2ν(1−ν)(1 − cos θ)`. -/
theorem upwind_modulus (ν θ : ℝ) :
    (1 - ν + ν * Real.cos θ) ^ 2 + (ν * Real.sin θ) ^ 2 =
      1 - 2 * ν * (1 - ν) * (1 - Real.cos θ) := by
  have h := Real.sin_sq_add_cos_sq θ
  linear_combination ν ^ 2 * h

/-- Hence `|g|² ≤ 1` whenever `0 ≤ ν ≤ 1` (the CFL condition). -/
theorem upwind_stable (ν θ : ℝ) (h0 : 0 ≤ ν) (h1 : ν ≤ 1) :
    (1 - ν + ν * Real.cos θ) ^ 2 + (ν * Real.sin θ) ^ 2 ≤ 1 := by
  rw [upwind_modulus]
  have hc := Real.cos_le_one θ
  have : 0 ≤ 2 * ν * (1 - ν) * (1 - Real.cos θ) := by
    apply mul_nonneg; apply mul_nonneg; linarith; linarith; linarith
  linarith

/-- DNS resolution: `N ~ Re^{9/4}`, i.e. `N⁴ = Re⁹`; for `Re = 10⁴`, `N = 10⁹`. -/
theorem dns_points : ((10 : ℕ) ^ 4) ^ 9 = ((10 : ℕ) ^ 9) ^ 4 := by norm_num

end WikiPhysics.CFD
