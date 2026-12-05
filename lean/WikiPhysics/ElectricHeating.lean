import WikiPhysics.Basic

/-!
# Electric heating

Checks for the Hebrew article "חימום חשמלי":

* Joule heating: with `V = IR`, `P = VI = I²R = V²/R`;
* a 2 kW element at 230 V has `R = 26.45 Ω`; in 0.5 mm nichrome wire (resistivity as a
  measured axiom) it is between 4.5 m and 5 m long;
* heat pump: from `Q_h = Q_c + W` and `Q_c/T_c = Q_h/T_h`, `COP = Q_h/W = T_h/(T_h - T_c)`;
  numbers for 35 °C from 0 °C and 55 °C from −10 °C;
* primary energy: a heat pump with COP 3 on 40%-efficient power uses less fuel than a 90% boiler;
* a 2 kW kettle heats 1 kg of water by 80 K in 167–168 s (heat capacity as an axiom);
* an electric shower: 5 L/min heated by 15 K needs about 5.2 kW;
* `1 kWh = 3412.14 BTU`.
-/

namespace WikiPhysics.ElectricHeating

open WikiPhysics

/-- Joule heating. -/
theorem joule (V I R : ℝ) (hR : R ≠ 0) (ohm : V = I * R) : V * I = I ^ 2 * R ∧ V * I = V ^ 2 / R := by
  subst ohm
  constructor
  · ring
  · field_simp <;> ring

/-- `R = V²/P` for 2 kW at 230 V. -/
theorem element_R : (230 : ℝ) ^ 2 / 2000 = 26.45 := by norm_num

/-- Resistivity of nichrome (Ni80Cr20), Ω·m. -/
axiom ρNiCr : ℝ
axiom ρNiCr_bar : (pm 1.10e-6 0.02e-6).mem ρNiCr

/-- Wire length `L = R A/ρ` for `d = 0.5` mm (`A = π (0.25 mm)²`): between 4.5 and 5 m. -/
theorem element_length :
    (4.5 : ℝ) < 26.45 * (Real.pi * (0.25e-3) ^ 2) / ρNiCr ∧
      26.45 * (Real.pi * (0.25e-3) ^ 2) / ρNiCr < 5 := by
  obtain ⟨h1, h2⟩ := ρNiCr_bar
  simp only [pm] at h1 h2
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hρ : 0 < ρNiCr := by linarith
  constructor
  · rw [lt_div_iff₀ hρ]; nlinarith
  · rw [div_lt_iff₀ hρ]; nlinarith

/-- Carnot heat pump. -/
theorem carnot_cop (Qh Qc W Th Tc : ℝ) (hTh : 0 < Th) (hTc : 0 < Tc) (hlt : Tc < Th)
    (hW : 0 < W) (first : Qh = Qc + W) (rev : Qc / Tc = Qh / Th) : Qh / W = Th / (Th - Tc) := by
  have hd : Th - Tc ≠ 0 := by linarith
  rw [div_eq_div_iff hW.ne' hd]
  rw [div_eq_div_iff hTc.ne' hTh.ne'] at rev
  subst first
  nlinarith [rev]

/-- Underfloor heating at 35 °C from 0 °C outside: Carnot COP between 8.8 and 8.9. -/
theorem cop_underfloor : (8.8 : ℝ) < 308.15 / (308.15 - 273.15) ∧
    (308.15 : ℝ) / (308.15 - 273.15) < 8.9 := by
  constructor <;> norm_num

/-- Radiators at 55 °C from -10 °C outside: Carnot COP about 5.05. -/
theorem cop_radiators : (5.0 : ℝ) < 328.15 / (328.15 - 263.15) ∧
    (328.15 : ℝ) / (328.15 - 263.15) < 5.1 := by
  constructor <;> norm_num

/-- Fuel per unit heat: heat pump (COP 3) on 40% power `1/1.2` beats a 90% boiler `1/0.9`,
while a resistance heater on the same power needs `1/0.4 = 2.5`. -/
theorem primary_energy : (1 : ℝ) / (0.4 * 3) < 1 / 0.9 ∧ (1 : ℝ) / 0.4 = 2.5 := by
  constructor <;> norm_num

/-- Specific heat capacity of liquid water near 25 °C, J/(kg·K). -/
axiom cw : ℝ
axiom cw_bar : (pm 4181.3 3).mem cw

/-- Kettle: `t = m c ΔT / P` with `m = 1` kg, `ΔT = 80` K, `P = 2000` W: 167–168 s. -/
theorem kettle_time : (167 : ℝ) < 1 * cw * 80 / 2000 ∧ 1 * cw * 80 / 2000 < (168 : ℝ) := by
  obtain ⟨h1, h2⟩ := cw_bar
  simp only [pm] at h1 h2
  constructor <;> linarith

/-- Shower: `P = ρ c V̇ ΔT` with `V̇ = 5/60000` m³/s, `ρ = 1000` kg/m³, `ΔT = 15` K:
between 5.2 and 5.3 kW. -/
theorem shower_power : (5200 : ℝ) < 1000 * cw * (5 / 60000) * 15 ∧
    1000 * cw * (5 / 60000) * 15 < (5300 : ℝ) := by
  obtain ⟨h1, h2⟩ := cw_bar
  simp only [pm] at h1 h2
  constructor <;> linarith

/-- One kilowatt-hour in British thermal units (IT BTU = 1055.05585 J). -/
theorem kwh_btu : (3412.1 : ℝ) < 3.6e6 / 1055.05585 ∧ (3.6e6 : ℝ) / 1055.05585 < 3412.2 := by
  constructor <;> norm_num

end WikiPhysics.ElectricHeating
