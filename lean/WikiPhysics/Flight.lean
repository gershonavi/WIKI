import WikiPhysics.Basic

/-!
# Flight

Checks for the Hebrew article "טיסה":

* buoyancy: a cubic metre of air at 20 °C and 1 atm has mass 1.204 kg (ideal gas), weight
  ≈ 11.8 N; helium gives a net lift of 1.03–1.04 kg per m³;
* the drag polar: `C_D0/C_L + C_L/(πeAR) ≥ 2√(C_D0/(πeAR))` (AM–GM), so
  `(L/D)_max = ½√(πeAR/C_D0)`, reached when induced drag equals parasite drag;
  for `AR = 7.5`, `e = 0.8`, `C_D0 = 0.03` it is between 12.5 and 12.6;
* level flight needs `T ≥ D = W/(L/D)`, i.e. `(T/W)(L/D) ≥ 1`;
* glide: distance = height × L/D, and the time scales as `1/√W`;
* propulsive efficiency `η_p = 2v/(v + v_j)`;
* Breguet: `R(W) = K (ln W₀ − ln W)` has `dR/dW = −K/W`;
* stagnation temperature `T₀ = T(1 + 0.2 M²)`; Mach angle 30° at M = 2;
* orbital speed at 400 km altitude, 7.67–7.68 km/s;
* scaling of flapping flight: `m^(7/6)/m = m^(1/6)`.
-/

namespace WikiPhysics.Flight

open WikiPhysics

/-! ## Buoyancy -/

/-- Density of an ideal gas, `ρ = pM/(RT)`. -/
noncomputable def rho (p Mmol T : ℝ) : ℝ := p * Mmol / (R * T)

theorem air_density :
    1.204 < rho 101325 0.028965 293.15 ∧ rho 101325 0.028965 293.15 < 1.205 := by
  norm_num [rho, R, kB, NA]

theorem air_weight : 11.8 < (1.204 : ℝ) * 9.80665 ∧ (1.205 : ℝ) * 9.80665 < 11.9 := by
  norm_num

/-- Net lift of helium per cubic metre at 20 °C, 1 atm. -/
theorem helium_lift :
    1.03 < rho 101325 0.028965 293.15 - rho 101325 0.0040026 293.15 ∧
      rho 101325 0.028965 293.15 - rho 101325 0.0040026 293.15 < 1.04 := by
  norm_num [rho, R, kB, NA]

/-- Hot air: at fixed pressure `ρ ∝ 1/T`, so air at 100 °C has `293.15/373.15` of the density
of air at 20 °C — the net lift is about a quarter of helium's. -/
theorem hot_air (pM : ℝ) (hR : R ≠ 0) :
    pM / (R * 373.15) = 293.15 / 373.15 * (pM / (R * 293.15)) := by
  field_simp <;> ring

/-! ## Lift-to-drag ratio -/

/-- AM–GM for the drag polar: `D/L = a/x + b x ≥ 2√(ab)`, in squared form. -/
theorem drag_polar_min (a b x : ℝ) (hx : x ≠ 0) : 4 * a * b ≤ (a / x + b * x) ^ 2 := by
  have key : (a / x + b * x) ^ 2 - 4 * a * b = (a / x - b * x) ^ 2 := by
    field_simp <;> ring
  nlinarith [sq_nonneg (a / x - b * x)]

/-- Equality holds when `a/x = b x`, i.e. induced drag equals parasite drag. -/
theorem drag_polar_eq (a b x : ℝ) (hx : x ≠ 0) (h : a / x = b * x) :
    (a / x + b * x) ^ 2 = 4 * a * b := by
  have h1 : a = b * x * x := by
    rw [div_eq_iff hx] at h
    linarith
  rw [h, h1]
  ring

/-- `(L/D)²_max = πeAR/(4 C_D0)` for the light aircraft of the article. -/
theorem ld_max_example :
    (12.5 : ℝ) ^ 2 < Real.pi * 0.8 * 7.5 / (4 * 0.03) ∧
      Real.pi * 0.8 * 7.5 / (4 * 0.03) < (12.6 : ℝ) ^ 2 := by
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

/-- Level flight: thrust must equal drag, and drag is `W/(L/D)`. -/
theorem takeoff_condition (T W LD : ℝ) (hW : 0 < W) (hLD : 0 < LD) (h : W / LD ≤ T) :
    1 ≤ T / W * LD := by
  rw [div_le_iff₀ hLD] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hW]
  linarith

/-- Glide time from height `H` at glide ratio `k` and speed `v ∝ √W`: doubling the weight
divides the time by `√2`. -/
theorem glide_time (H k c W : ℝ) (hc : 0 < c) (hW : 0 < W) :
    H * k / (c * Real.sqrt (2 * W)) = H * k / (c * Real.sqrt W) / Real.sqrt 2 := by
  rw [Real.sqrt_mul (show (0 : ℝ) ≤ 2 by norm_num) W, div_div]
  congr 1
  ring

/-! ## Propulsion -/

/-- Thrust `ṁ(v_j - v)` times flight speed `v`, divided by the kinetic power added to the jet,
`½ṁ(v_j² - v²)`. -/
theorem propulsive_efficiency (mdot v vj : ℝ) (hm : mdot ≠ 0) (hv : vj ≠ v) (hs : vj + v ≠ 0) :
    mdot * (vj - v) * v / (mdot * (vj ^ 2 - v ^ 2) / 2) = 2 * v / (v + vj) := by
  have h1 : vj - v ≠ 0 := sub_ne_zero.mpr hv
  have h2 : vj ^ 2 - v ^ 2 = (vj - v) * (vj + v) := by ring
  rw [h2]
  have h3 : v + vj ≠ 0 := by rwa [add_comm]
  field_simp <;> ring

/-- Breguet: the range flown while the weight falls from `W₀` to `W` obeys `dR/dW = −K/W`. -/
theorem breguet (K W0 W : ℝ) (hW : W ≠ 0) :
    HasDerivAt (fun w => K * (Real.log W0 - Real.log w)) (-K / W) W := by
  have h := ((hasDerivAt_const W (Real.log W0)).sub (Real.hasDerivAt_log hW)).const_mul K
  exact h.congr_deriv (by ring)

/-! ## High speed -/

/-- Stagnation temperature for Concorde (M = 2.04, 217 K) and for re-entry (M = 25, 220 K). -/
theorem stagnation :
    397 < (217 : ℝ) * (1 + 0.2 * 2.04 ^ 2) ∧ (217 : ℝ) * (1 + 0.2 * 2.04 ^ 2) < 398 ∧
      (220 : ℝ) * (1 + 0.2 * 25 ^ 2) = 27720 := by
  norm_num

/-- Mach angle at M = 2: `sin μ = 1/2`, i.e. μ = 30°. -/
theorem mach_two : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six

/-- Circular orbit at 400 km altitude: `v² = GM/r` lies between `7670²` and `7675²`. -/
theorem orbital_speed :
    (7670 : ℝ) ^ 2 < 3.986004418e14 / (6.371e6 + 4.0e5) ∧
      3.986004418e14 / (6.371e6 + 4.0e5) < (7675 : ℝ) ^ 2 := by
  norm_num

/-! ## Scaling of flapping flight -/

/-- Required power `∝ m^(7/6)`, so power per unit mass `∝ m^(1/6)`. -/
theorem specific_power (m : ℝ) (hm : 0 < m) : m ^ ((7 : ℝ) / 6) / m = m ^ ((1 : ℝ) / 6) := by
  rw [show (1 : ℝ) / 6 = 7 / 6 - 1 by norm_num, Real.rpow_sub hm, Real.rpow_one]

end WikiPhysics.Flight
