import Mathlib

/-!
# Geomagnetic trap (dipole magnetic bottle)

Theory: dipole field B = B0/L^3 at the equator, loss cone
sin^2 α_lc = 1/(L^3 sqrt(4 - 3/L)), gradient-drift period
τ_d = 2π q B0 R_E^2 / (3 L W).

Worked example (article): L = 4, B0 = 30000 nT, 1 MeV proton.

No experimental axiom: B0 = 30000 nT is a rounded textbook value,
and the checks below are arithmetic consequences of the formulas.
-/

namespace WikiPhysics.GeomagneticTrap

noncomputable section

/-- equatorial field on shell L, in nT -/
def Beq (B0 L : ℝ) : ℝ := B0 / L ^ 3

/-- sin^2 of the equatorial loss-cone angle -/
def lossCone (L : ℝ) : ℝ := 1 / (L ^ 3 * Real.sqrt (4 - 3 / L))

/-- gradient drift period (s) for an equatorially mirroring particle -/
def driftPeriod (q B0 RE L W : ℝ) : ℝ := 2 * Real.pi * q * B0 * RE ^ 2 / (3 * L * W)

theorem Beq_L4 : Beq 30000 4 = 468.75 := by
  unfold Beq; norm_num

/-- the equatorial field falls as L^-3: doubling L divides it by 8 -/
theorem Beq_double (B0 L : ℝ) (hL : L ≠ 0) : Beq B0 (2 * L) = Beq B0 L / 8 := by
  unfold Beq
  first | (field_simp; ring) | field_simp

theorem sqrt_325_bounds : 1.802 < Real.sqrt 3.25 ∧ Real.sqrt 3.25 < 1.803 := by
  constructor
  · rw [show (1.802 : ℝ) = Real.sqrt (1.802 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (1.803 : ℝ) = Real.sqrt (1.803 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- loss cone at L = 4: sin^2 α_lc ≈ 0.00867 -/
theorem lossCone_L4 : 0.0086 < lossCone 4 ∧ lossCone 4 < 0.0088 := by
  have h : (4 : ℝ) - 3 / 4 = 3.25 := by norm_num
  obtain ⟨h1, h2⟩ := sqrt_325_bounds
  unfold lossCone
  rw [h]
  have hp : 0 < Real.sqrt 3.25 := by linarith
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-- drift period of a 1 MeV proton on L = 4 is between 630 and 645 s (about 11 min) -/
theorem driftPeriod_example :
    630 < driftPeriod (1.602176634e-19) (3e-5) (6.371e6) 4 (1.602176634e-13) ∧
    driftPeriod (1.602176634e-19) (3e-5) (6.371e6) 4 (1.602176634e-13) < 645 := by
  unfold driftPeriod
  have hp1 := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

/-- drift period scales as 1/(L W) -/
theorem driftPeriod_scaling (q B0 RE L W : ℝ) (hL : L ≠ 0) (hW : W ≠ 0) :
    driftPeriod q B0 RE (2 * L) W = driftPeriod q B0 RE L W / 2 := by
  unfold driftPeriod
  first | (field_simp; ring) | field_simp

end

end WikiPhysics.GeomagneticTrap
