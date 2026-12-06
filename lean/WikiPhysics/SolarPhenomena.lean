import WikiPhysics.Basic

/-!
# Solar phenomena — worked numbers

* the solar constant from the Stefan–Boltzmann law, S = σT⁴(R☉/d)², with T = 5772 K, against the
  measured total solar irradiance (Kopp & Lean 2011); a 6000 K Sun is excluded;
* light travel time 1 AU / c ≈ 499 s;
* largest flare 6 × 10²⁵ J ≈ 1/6 of one second of solar luminosity and ≈ 1.4 × 10¹⁰ Mt of TNT;
* kinetic energy of a solar-wind proton at 400 and 750 km/s;
* hydrogen burning: 6.2 × 10¹¹ kg/s × 0.712 % × c² ≈ 4 × 10²⁶ W;
* CME transit time at 1000 km/s ≈ 1.7 days.
-/

namespace WikiPhysics.SolarPhenomena

/-- Stefan–Boltzmann constant (exact in SI, rounded to 10 digits here). -/
def sigma : ℝ := 5.670374419e-8
/-- Nominal solar radius (IAU 2015) and the astronomical unit (m). -/
def Rsun : ℝ := 6.957e8
def AU : ℝ := 1.495978707e11

/-- Irradiance at 1 AU from a black-body Sun of temperature T. -/
noncomputable def S (T : ℝ) : ℝ := sigma * T ^ 4 * (Rsun / AU) ^ 2

theorem S_5772 : (1361.0 : ℝ) < S 5772 ∧ S 5772 < 1361.3 := by
  unfold S sigma Rsun AU; constructor <;> norm_num

/-- Kopp & Lean (2011), SORCE/TIM: TSI = 1360.8 ± 0.5 W/m². -/
axiom TSI : ℝ
axiom TSI_measured : (pm 1360.8 0.5).mem TSI

theorem blackbody_within_error_bar : (pm 1360.8 0.5).mem (S 5772) := by
  obtain ⟨h1, h2⟩ := S_5772
  constructor
  · change (1360.8 : ℝ) - 0.5 ≤ _; linarith
  · change _ ≤ (1360.8 : ℝ) + 0.5; linarith

/-- The often-quoted "6000 K Sun" gives ≈ 1589 W/m²: excluded. -/
theorem sun_6000K_excluded : ¬ (pm 1360.8 0.5).mem (S 6000) := by
  unfold S sigma Rsun AU; rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Light travel time 1 AU / c ∈ (499.0, 499.01) s. -/
theorem light_time : (499.0 : ℝ) < AU / c ∧ AU / c < 499.01 := by
  unfold AU c; constructor <;> norm_num

/-- Largest flares: 6 × 10²⁵ J is between 0.156 and 0.157 of L☉ × 1 s (L☉ = 3.828 × 10²⁶ W)… -/
theorem flare_fraction : (0.156 : ℝ) < 6e25 / 3.828e26 ∧ (6e25 : ℝ) / 3.828e26 < 0.157 := by
  constructor <;> norm_num

/-- … and (1.43, 1.44) × 10¹⁰ megatons of TNT (1 Mt = 4.184 × 10¹⁵ J), not 1.6 × 10¹¹. -/
theorem flare_megatons : (1.43e10 : ℝ) < 6e25 / 4.184e15 ∧ (6e25 : ℝ) / 4.184e15 < 1.44e10 ∧
    (6e25 : ℝ) / 4.184e15 < 160e9 / 10 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Solar-wind proton kinetic energy ½ m_p v² in eV: 400 km/s → (835, 836) eV,
750 km/s → (2936, 2937) eV. -/
theorem wind_proton_energy :
    (835 : ℝ) < 0.5 * 1.67262192e-27 * 400e3 ^ 2 / e ∧ 0.5 * 1.67262192e-27 * 400e3 ^ 2 / e < (836 : ℝ) ∧
    (2936 : ℝ) < 0.5 * 1.67262192e-27 * 750e3 ^ 2 / e ∧ 0.5 * 1.67262192e-27 * 750e3 ^ 2 / e < (2937 : ℝ) := by
  unfold e; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Hydrogen burning: 6.2 × 10¹¹ kg/s × 0.00712 × c² ∈ (3.96, 3.97) × 10²⁶ W. -/
theorem fusion_power : (3.96e26 : ℝ) < 6.2e11 * 0.00712 * c ^ 2 ∧ 6.2e11 * 0.00712 * c ^ 2 < (3.97e26 : ℝ) := by
  unfold c; constructor <;> norm_num

/-- Luminosity from the measured irradiance: 4π d² × 1361 ∈ (3.82, 3.83) × 10²⁶ W. -/
theorem luminosity : (3.82e26 : ℝ) < 4 * Real.pi * AU ^ 2 * 1361 ∧ 4 * Real.pi * AU ^ 2 * 1361 < (3.83e26 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  unfold AU; constructor <;> nlinarith

/-- A CME at 1000 km/s crosses 1 AU in (1.73, 1.74) days. -/
theorem cme_transit : (1.73 : ℝ) < AU / 1e6 / 86400 ∧ AU / 1e6 / 86400 < 1.74 := by
  unfold AU; constructor <;> norm_num

/-- Naked-eye sunspot: 50 000 km at 1 AU subtends 3.34 × 10⁻⁴ rad (≈ 69″). -/
theorem spot_angle : (3.34e-4 : ℝ) < 5e7 / AU ∧ 5e7 / AU < (3.35e-4 : ℝ) := by
  unfold AU; constructor <;> norm_num

end WikiPhysics.SolarPhenomena
