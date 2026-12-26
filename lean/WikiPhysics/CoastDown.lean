import WikiPhysics.Basic

/-!
# Coast-down / run-down of machines (האטה חופשית (מכונות))

**No experimental axiom.** The article's numbers (a 1500 kg car, a 6 MW reactor coolant
pump, a motor with J = 0.5 kg m²) are design examples, not measurements. Proved here:
* for a quadratic loss torque the run-down law `ω(t) = ω₀/(1 + t/τ)` has derivative
  `−ω(t)²/(ω₀ τ)`, i.e. it solves `J ω' = −(M₀/ω₀²) ω²` with `τ = J ω₀/M₀` (`HasDerivAt`);
* the coasting distance: `d/dv [ (m/2C) ln(A + C v²) ] = m v/(A + C v²)`, the integrand
  of `dx = −m v dv/(A + C v²)`;
* the inertia from two run-downs, `J = J₁ ω̇_b/(ω̇_a − ω̇_b)`, follows from equal losses;
* the numbers: initial deceleration at 100 km/h between 0.30 and 0.31 m/s², the pump
  time constant between 12.3 and 12.4 s, and the coast-down fit C between 0.395 and 0.397.
-/

namespace WikiPhysics.CoastDown

theorem quadratic_rundown (ω0 τ t : ℝ) (hω : ω0 ≠ 0) (hτ : τ ≠ 0) (h1 : 1 + t / τ ≠ 0) :
    HasDerivAt (fun s => ω0 * (1 + s / τ)⁻¹) (-(ω0 * (1 + t / τ)⁻¹) ^ 2 / (ω0 * τ)) t := by
  have h := ((((hasDerivAt_id' t).div_const τ).const_add 1).inv h1).const_mul ω0
  convert h using 1
  first
  | (field_simp; ring)
  | field_simp

theorem distance_integrand (m A C v : ℝ) (hC : C ≠ 0) (hw : A + C * v ^ 2 ≠ 0) :
    HasDerivAt (fun u => m / (2 * C) * Real.log (A + C * u ^ 2)) (m * v / (A + C * v ^ 2)) v := by
  have h := ((((hasDerivAt_pow 2 v).const_mul C).const_add A).log hw).const_mul (m / (2 * C))
  convert h using 1
  first
  | (field_simp; ring)
  | (simp; field_simp; ring)
  | field_simp

theorem inertia_two_runs (J J1 a b : ℝ) (hab : a - b ≠ 0) (heq : J * a = (J + J1) * b) :
    J = J1 * b / (a - b) := by
  rw [eq_div_iff hab]; linarith

theorem car_deceleration :
    (0.30:ℝ) < (147.15 + 0.396 * (100 / 3.6) ^ 2) / 1500 ∧
    (147.15 + 0.396 * (100 / 3.6) ^ 2) / 1500 < (0.31:ℝ) := by
  constructor <;> norm_num

theorem pump_tau : (12.3:ℝ) < 3000 * 157 ^ 2 / 6e6 ∧ (3000:ℝ) * 157 ^ 2 / 6e6 < 12.4 := by
  constructor <;> norm_num

theorem fit_C : (0.395:ℝ) < 1500 * (0.2631 - 0.11643) / (625 - 69.444) ∧
    (1500:ℝ) * (0.2631 - 0.11643) / (625 - 69.444) < 0.397 := by
  constructor <;> norm_num

end WikiPhysics.CoastDown
