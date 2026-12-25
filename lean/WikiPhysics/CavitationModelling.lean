import WikiPhysics.Basic

/-!
# Cavitation modelling (מידול קוויטציה)

**No experimental axiom.** The article explains the model equations with illustrative numbers
(water and air at 1 atm, a 10 µm nucleus); they are not compared with a measurement. Exact checks:
* Rayleigh's energy balance `2πρR³Ṙ² = (4/3)π(R₀³ − R³)Δp` gives
  `Ṙ² = (2Δp/3ρ)(R₀³/R³ − 1)`;
* the asymptotic growth speed `√(2Δp/3ρ)` for `Δp = 1 bar`, `ρ = 998 kg/m³` lies between
  8.17 and 8.18 m/s;
* Wood's equation for an air–water mixture (`ρ_g = 1.2`, `c_g = 343`, `ρ_l = 998`,
  `c_l = 1482`) at `α = 1/2`: `c²` between `23.7²` and `23.8²` (m/s)²;
* Schnerr–Sauer: `α = nV/(1 + nV)` iff `nV = α/(1 − α)` (V the volume of one bubble);
* cavitation number `σ = (p − p_v)/(½ρU²)` for the example (1 m depth, 10 m/s) between 2.17 and 2.19.
-/

namespace WikiPhysics.CavitationModelling

open Real

theorem rayleigh_energy (ρ R R0 Rd Δp : ℝ) (hρ : 0 < ρ) (hR : 0 < R)
    (h : 2 * π * ρ * R ^ 3 * Rd ^ 2 = 4 / 3 * π * (R0 ^ 3 - R ^ 3) * Δp) :
    Rd ^ 2 = 2 * Δp / (3 * ρ) * (R0 ^ 3 / R ^ 3 - 1) := by
  have hpi := Real.pi_pos
  have hR3 : 0 < R ^ 3 := by positivity
  field_simp
  nlinarith [h]

theorem growth_speed : (8.17:ℝ) < Real.sqrt (2 * 1e5 / (3 * 998)) ∧
    Real.sqrt (2 * 1e5 / (3 * 998)) < 8.18 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

noncomputable def wood_c2 (α : ℝ) : ℝ :=
  1 / ((α * 1.2 + (1 - α) * 998) * (α / (1.2 * 343 ^ 2) + (1 - α) / (998 * 1482 ^ 2)))

theorem wood_half : (23.7:ℝ) ^ 2 < wood_c2 (1 / 2) ∧ wood_c2 (1 / 2) < (23.8:ℝ) ^ 2 := by
  unfold wood_c2; constructor <;> norm_num

theorem schnerr_sauer (α nV : ℝ) (h1 : α < 1) (hn : 0 ≤ nV) :
    α = nV / (1 + nV) ↔ nV = α / (1 - α) := by
  have h2 : (1 - α) ≠ 0 := by linarith
  have h3 : (1 + nV) ≠ 0 := by linarith
  constructor
  · intro h; rw [h]; field_simp; ring
  · intro h; rw [h]; field_simp; ring

theorem cavitation_number :
    (2.17:ℝ) < (101325 + 998 * 9.81 * 1 - 2339) / (0.5 * 998 * 10 ^ 2) ∧
      (101325 + 998 * 9.81 * 1 - 2339) / (0.5 * 998 * 10 ^ 2) < (2.19:ℝ) := by
  constructor <;> norm_num

end WikiPhysics.CavitationModelling
