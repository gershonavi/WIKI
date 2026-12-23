import WikiPhysics.Basic

/-!
# Aircraft gross weight — weight limits, landing sink energy, Breguet factor

* Experimental axiom: Earth's gravitational parameter (IERS Conventions 2010),
  GM = 3.986004418·10¹⁴ ± 8·10⁵ m³ s⁻²; with R = 6371 km it gives g = GM/R² ∈ [9.8202, 9.8203]
  (propagated bar, no rotation; used only to turn masses into weights).
* Arithmetic on a 737-800-class airliner (rounded public figures, tonnes): OEW 41.4 < MZFW 62.7
  < MLW 66.4 < MTOW 79.0 < MTW 79.2; maximum payload 21.3 t; fuel that must be burned (or dumped)
  between a maximum-weight take-off and landing is 12.6 t; taxi allowance 0.2 t.
* Landing design sink rate 10 ft/s = 3.048 m/s: kinetic energy per kilogram ½v² ≈ 4.645 J/kg,
  equal to a free drop of ≈ 0.47 m.
* Breguet prefactor V(L/D)/(c g) with V = 230 m/s, L/D = 17, c = 1.7·10⁻⁵ kg N⁻¹ s⁻¹, g = 9.81
  is ≈ 2.34·10⁷ m (the range is this times ln(W₀/W₁); the logarithm is not evaluated here).
-/

namespace WikiPhysics.AircraftGrossWeight

def iersGM : Bar := ⟨3.986004418e14 - 8e5, 3.986004418e14 + 8e5⟩

axiom earthGM : ℝ
axiom GM_measured : iersGM.mem earthGM

theorem g_bar : (9.8202 : ℝ) ≤ earthGM / 6371e3 ^ 2 ∧ earthGM / 6371e3 ^ 2 ≤ (9.8203 : ℝ) := by
  obtain ⟨h1, h2⟩ := GM_measured
  have h1' : (3.986004418e14 - 8e5 : ℝ) ≤ earthGM := h1
  have h2' : earthGM ≤ (3.986004418e14 + 8e5 : ℝ) := h2
  constructor
  · rw [le_div_iff₀ (by norm_num)]; linarith
  · rw [div_le_iff₀ (by norm_num)]; linarith

theorem limits_ordered :
    (41.4 : ℝ) < 62.7 ∧ (62.7 : ℝ) < 66.4 ∧ (66.4 : ℝ) < 79.0 ∧ (79.0 : ℝ) < 79.2 := by
  norm_num

theorem payload_and_fuel :
    (62.7 : ℝ) - 41.4 = 21.3 ∧ (79.0 : ℝ) - 66.4 = 12.6 ∧ (79.2 : ℝ) - 79.0 = 0.2 := by
  norm_num

theorem sink_energy :
    (4.645 : ℝ) ≤ (1 / 2) * 3.048 ^ 2 ∧ (1 / 2 : ℝ) * 3.048 ^ 2 ≤ 4.646 := by
  constructor <;> norm_num

theorem equivalent_drop :
    (0.473 : ℝ) ≤ 3.048 ^ 2 / (2 * 9.81) ∧ (3.048 ^ 2 / (2 * 9.81) : ℝ) ≤ 0.474 := by
  constructor <;> norm_num

theorem breguet_prefactor :
    (2.34e7 : ℝ) ≤ 230 * 17 / (1.7e-5 * 9.81) ∧ (230 * 17 / (1.7e-5 * 9.81) : ℝ) ≤ 2.35e7 := by
  constructor <;> norm_num

end WikiPhysics.AircraftGrossWeight
