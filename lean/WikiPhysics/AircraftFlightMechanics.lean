import WikiPhysics.Basic

/-!
# Aircraft flight mechanics — climb, turn, load factor

* Experimental axiom: Earth's gravitational parameter (IERS Conventions 2010),
  GM = 3.986004418·10¹⁴ ± 8·10⁵ m³ s⁻².
* Propagated bar: GM/R² at the mean radius R = 6371 km lies in [9.8202, 9.8203] m s⁻² (no rotation,
  no oblateness). Used only as the "g" of the worked examples; it is not a test of flight mechanics.
* Theory (algebra): in a steady straight climb at path angle γ the balance along and normal to the
  path gives L = W cos γ and T = D + W sin γ, so L ≤ W, and L = 0 in vertical flight; in a level
  coordinated turn at bank φ, L cos φ = W gives the load factor n = 1/cos φ = 2 at φ = 60°, and the
  stall speed grows by √n; the turn radius is V²/(g tan φ).
-/

namespace WikiPhysics.AircraftFlightMechanics

def iersGM : Bar := ⟨3.986004418e14 - 8e5, 3.986004418e14 + 8e5⟩

axiom earthGM : ℝ
axiom GM_measured : iersGM.mem earthGM

theorem surface_gravity (gm : ℝ) (h : iersGM.mem gm) :
    (9.8202 : ℝ) ≤ gm / 6371e3 ^ 2 ∧ gm / 6371e3 ^ 2 ≤ (9.8203 : ℝ) := by
  obtain ⟨h1, h2⟩ := h
  have h1' : (3.986004418e14 - 8e5 : ℝ) ≤ gm := h1
  have h2' : gm ≤ (3.986004418e14 + 8e5 : ℝ) := h2
  constructor
  · rw [le_div_iff₀ (by norm_num)]; linarith
  · rw [div_le_iff₀ (by norm_num)]; linarith

/-- Normal to the path: L − W cos γ = 0; along it: T − D − W sin γ = 0. -/
theorem climb_balance (L W T D γ : ℝ) (hn : L - W * Real.cos γ = 0)
    (ht : T - D - W * Real.sin γ = 0) :
    L = W * Real.cos γ ∧ T = D + W * Real.sin γ := by
  constructor <;> linarith

theorem climb_lift_le_weight (W γ : ℝ) (hW : 0 ≤ W) : W * Real.cos γ ≤ W := by
  have := Real.cos_le_one γ
  nlinarith

theorem vertical_no_lift (W : ℝ) : W * Real.cos (Real.pi / 2) = 0 := by
  rw [Real.cos_pi_div_two, mul_zero]

theorem load_factor_sixty : 1 / Real.cos (Real.pi / 3) = 2 := by
  rw [Real.cos_pi_div_three]; norm_num

theorem stall_speed_factor : (1.414 : ℝ) ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ (1.4143 : ℝ) := by
  constructor
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  · rw [Real.sqrt_le_left (by norm_num)]; norm_num

/-- Turn radius at 100 m/s and 45° bank (tan = 1) with g = 9.81: about 1019 m. -/
theorem turn_radius_45 : (1019 : ℝ) ≤ 100 ^ 2 / (9.81 * 1) ∧ (100 ^ 2 / (9.81 * 1) : ℝ) ≤ 1020 := by
  constructor <;> norm_num

end WikiPhysics.AircraftFlightMechanics
