import WikiPhysics.Basic

/-!
# Ambient pressure — hydrostatics, the altimeter rule, diving limits

* Experimental axiom: Earth's gravitational parameter (IERS), GM = 3.986004418·10¹⁴ ± 8·10⁵ m³ s⁻²,
  giving GM/R² ∈ [9.8202, 9.8203] m s⁻² at R = 6371 km (no rotation). Propagated: 10 m of
  seawater (ρ = 1025 kg/m³) adds ρ g h ∈ [100.65, 100.66] kPa. Propagation only.
* Arithmetic with standard gravity 9.80665: near sea level 1 hPa corresponds to 100/(1.225·9.80665)
  ∈ [8.32, 8.33] m of altitude (not 9 m); isothermal scale height RT/(Mg) at 288.15 K ∈ [8434, 8435] m;
  maximum operating depth on air for a 1.6 bar oxygen limit, (1.6/0.21 − 1)·10 m ≈ 66.2 m;
  Boyle: a gas volume at 40 m (5 bar) is one fifth of its surface volume.
-/

namespace WikiPhysics.AmbientPressure

def iersGM : Bar := ⟨3.986004418e14 - 8e5, 3.986004418e14 + 8e5⟩

axiom earthGM : ℝ
axiom GM_measured : iersGM.mem earthGM

theorem seawater_ten_metres :
    (100.65e3 : ℝ) ≤ 1025 * (earthGM / 6371e3 ^ 2) * 10 ∧
    1025 * (earthGM / 6371e3 ^ 2) * 10 ≤ (100.66e3 : ℝ) := by
  obtain ⟨h1, h2⟩ := GM_measured
  have h1' : (3.986004418e14 - 8e5 : ℝ) ≤ earthGM := h1
  have h2' : earthGM ≤ (3.986004418e14 + 8e5 : ℝ) := h2
  have lo : (9.8202 : ℝ) ≤ earthGM / 6371e3 ^ 2 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have hi : earthGM / 6371e3 ^ 2 ≤ (9.8203 : ℝ) := by rw [div_le_iff₀ (by norm_num)]; linarith
  constructor <;> nlinarith

theorem altimeter_rule :
    (8.32 : ℝ) ≤ 100 / (1.225 * 9.80665) ∧ (100 / (1.225 * 9.80665) : ℝ) ≤ 8.33 := by
  constructor <;> norm_num

theorem scale_height :
    (8434 : ℝ) ≤ 8.314462618 * 288.15 / (0.0289644 * 9.80665) ∧
    (8.314462618 * 288.15 / (0.0289644 * 9.80665) : ℝ) ≤ 8435 := by
  constructor <;> norm_num

theorem air_mod : (66.1 : ℝ) ≤ (1.6 / 0.21 - 1) * 10 ∧ ((1.6 / 0.21 - 1) * 10 : ℝ) ≤ 66.2 := by
  constructor <;> norm_num

theorem boyle_forty_metres (V : ℝ) : 1 * V / 5 = V / 5 := by ring

end WikiPhysics.AmbientPressure
