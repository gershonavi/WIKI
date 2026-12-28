import WikiPhysics.Basic

/-!
# Weber (unit) — ובר (יחידת מידה)

* `flux_from_charge`: if I = N Φ′/R then the charge that flows is N ΔΦ/R (stated for a constant rate).
* `quanta_per_weber`: 2e/h = 4.8359784841…e14 flux quanta in one weber, exact SI constants.
* `transformer`, `transformer_core`: Φ = V/(√2 π f N) for 230 V, 50 Hz, 1000 turns, in squared form for √2.
* `hemisphere`: d/dθ of (1/2) sin²θ is sinθ cosθ, the integral behind Φ = 2πR²B; `earth_flux`: 7.9e9 Wb.
* `flip_coil`, `squid`: worked numbers.

No experimental axiom: this is a unit, defined by relations between SI units; the sizes in nature are orders of magnitude.
-/

namespace WikiPhysics.WeberUnit

noncomputable section

theorem flux_from_charge (N R dΦ dt I : ℝ) (hR : R ≠ 0) (ht : dt ≠ 0) (h : I * R = N * (dΦ / dt)) : I * dt = N * dΦ / R := by
  rw [eq_div_iff hR]
  have h2 : dΦ / dt * dt = dΦ := div_mul_cancel₀ _ ht
  linear_combination dt * h + N * h2

theorem quanta_per_weber : |2 * e / WikiPhysics.h - (4.8359784841e14 : ℝ)| < 1e5 := by
  unfold e WikiPhysics.h; rw [abs_lt]; constructor <;> norm_num

/-- Φ² = V²/(2π²f²N²), with V = 230 V, f = 50 Hz, N = 1000: Φ lies between 1.035 and 1.036 mWb -/
theorem transformer : (1.035e-3 : ℝ) ^ 2 < 230 ^ 2 / (2 * Real.pi ^ 2 * 50 ^ 2 * 1000 ^ 2) ∧
    230 ^ 2 / (2 * Real.pi ^ 2 * 50 ^ 2 * 1000 ^ 2) < (1.036e-3 : ℝ) ^ 2 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have p1 : (9.869 : ℝ) < Real.pi ^ 2 := by nlinarith
  have p2 : Real.pi ^ 2 < (9.8697 : ℝ) := by nlinarith
  have hp : (0 : ℝ) < 2 * Real.pi ^ 2 * 50 ^ 2 * 1000 ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem hemisphere (θ : ℝ) : HasDerivAt (fun s => Real.sin s ^ 2 / 2) (Real.sin θ * Real.cos θ) θ := by
  have h1 := ((Real.hasDerivAt_sin θ).pow 2).div_const 2
  convert h1 using 1
  push_cast
  ring

theorem earth_flux : |2 * Real.pi * (6.371e6) ^ 2 * 3.1e-5 - (7.906e9 : ℝ)| < 1e7 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  rw [abs_lt]; constructor <;> nlinarith

theorem flip_coil : 100 * (2 * 5e-5) / 0.1 = (0.1 : ℝ) := by norm_num

/-- the field that puts one flux quantum through 1 µm², in tesla -/
theorem squid : |WikiPhysics.h / (2 * e) / 1e-12 - (2.068e-3 : ℝ)| < 1e-6 := by
  unfold e WikiPhysics.h; rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.WeberUnit
