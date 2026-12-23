import WikiPhysics.Basic

/-!
# Aerodynamic force — resolution into lift and drag, coefficients, best L/D

* Experimental axiom: molar gas constant, Moldover et al. (1988), R = 8.314471 ± 0.000014.
* Within: the exact SI value N_A k_B = 8.314462618… lies in the bar.
* Propagated bar: sea-level ISA air density ρ = pM/(RT) (p = 101325 Pa, M = 0.0289644 kg/mol,
  T = 288.15 K) lies in [1.2249, 1.2251] kg/m³; with it a Cessna 172 (m = 1043 kg, S = 16.2 m²)
  in level flight at 55 m/s needs C_L = 2mg/(ρV²S) ∈ [0.340, 0.342]. Propagation of the
  axiom's bar, not a test of aerodynamics.
* Theory (algebra): for a normal force N on a flat plate at angle α, L = N cos α and D = N sin α
  satisfy L² + D² = N²; for the parabolic polar C_D = C_D0 + kC_L² the ratio C_L/C_D is maximal
  at C_L² = C_D0/k with (L/D)_max = 1/(2√(C_D0 k)); thin-aerofoil c_l = 2πα gives 0.548 at 5°.
-/

namespace WikiPhysics.AerodynamicForce

def moldoverR : Bar := ⟨8.314471 - 0.000014, 8.314471 + 0.000014⟩

axiom gasConstant : ℝ
axiom moldover_measured : moldoverR.mem gasConstant

theorem si_within_error_bar : moldoverR.mem (6.02214076e23 * 1.380649e-23) := by
  show (8.314471 - 0.000014 : ℝ) ≤ 6.02214076e23 * 1.380649e-23 ∧
    (6.02214076e23 * 1.380649e-23 : ℝ) ≤ 8.314471 + 0.000014
  constructor <;> norm_num

theorem isa_density (R : ℝ) (hR : moldoverR.mem R) :
    (1.2249 : ℝ) ≤ 101325 * 0.0289644 / (R * 288.15) ∧
    101325 * 0.0289644 / (R * 288.15) ≤ (1.2251 : ℝ) := by
  obtain ⟨h1, h2⟩ := hR
  have h1' : (8.314471 - 0.000014 : ℝ) ≤ R := h1
  have h2' : R ≤ (8.314471 + 0.000014 : ℝ) := h2
  have hp : (0 : ℝ) < R * 288.15 := by nlinarith
  constructor
  · rw [le_div_iff₀ hp]; nlinarith
  · rw [div_le_iff₀ hp]; nlinarith

/-- C_L = 2 m g R T / (p M V² S), linear in R. -/
theorem cessna_lift_coefficient (R : ℝ) (hR : moldoverR.mem R) :
    (0.340 : ℝ) ≤ 2 * 1043 * 9.80665 * R * 288.15 / (101325 * 0.0289644 * 55 ^ 2 * 16.2) ∧
    2 * 1043 * 9.80665 * R * 288.15 / (101325 * 0.0289644 * 55 ^ 2 * 16.2) ≤ (0.342 : ℝ) := by
  obtain ⟨h1, h2⟩ := hR
  have h1' : (8.314471 - 0.000014 : ℝ) ≤ R := h1
  have h2' : R ≤ (8.314471 + 0.000014 : ℝ) := h2
  constructor
  · rw [le_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_le_iff₀ (by norm_num)]; nlinarith

theorem resultant (N α : ℝ) : (N * Real.cos α) ^ 2 + (N * Real.sin α) ^ 2 = N ^ 2 := by
  have := Real.cos_sq_add_sin_sq α
  nlinarith [this]

/-- C_L/C_D ≤ 1/(2√(C_D0 k)) for every C_L, by AM–GM: C_D0 + k C_L² ≥ 2 √(C_D0 k) C_L. -/
theorem best_glide (c0 k CL : ℝ) (hc : 0 < c0) (hk : 0 < k) (hCL : 0 ≤ CL) :
    2 * Real.sqrt (c0 * k) * CL ≤ c0 + k * CL ^ 2 := by
  have hs : Real.sqrt (c0 * k) ^ 2 = c0 * k := Real.sq_sqrt (by positivity)
  have hsk : Real.sqrt (c0 * k) = Real.sqrt c0 * Real.sqrt k := Real.sqrt_mul hc.le k
  have h0 : Real.sqrt c0 ^ 2 = c0 := Real.sq_sqrt hc.le
  have h1 : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk.le
  rw [hsk]
  nlinarith [sq_nonneg (Real.sqrt c0 - Real.sqrt k * CL)]

theorem cessna_best_glide :
    (13.1 : ℝ) ≤ Real.sqrt (0.027 * (Real.pi * 0.8 * 7.5)) / (2 * 0.027) ∧
    Real.sqrt (0.027 * (Real.pi * 0.8 * 7.5)) / (2 * 0.027) ≤ (13.3 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have lo : (0.7074 : ℝ) ≤ Real.sqrt (0.027 * (Real.pi * 0.8 * 7.5)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith
  have hi : Real.sqrt (0.027 * (Real.pi * 0.8 * 7.5)) ≤ (0.7182 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  constructor
  · rw [le_div_iff₀ (by norm_num)]; linarith
  · rw [div_le_iff₀ (by norm_num)]; linarith

theorem thin_aerofoil_5deg :
    (0.548 : ℝ) ≤ 2 * Real.pi * (5 * Real.pi / 180) ∧
    2 * Real.pi * (5 * Real.pi / 180) ≤ (0.549 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor <;> nlinarith

theorem car_drag_power :
    (1 / 2 : ℝ) * 1.204 * 30 ^ 2 * 0.30 * 2.2 = 357.588 ∧
    (357.588 : ℝ) * 30 = 10727.64 := by
  constructor <;> norm_num

end WikiPhysics.AerodynamicForce
