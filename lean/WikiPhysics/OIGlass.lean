import WikiPhysics.Basic

/-!
# O-I Glass — batch chemistry, bottle stresses, thermal shock, Paschen minimum

* Experimental axiom: the standard atomic weight of sodium, Ar(Na) = 22.98976928 ± 0.00000002
  (CIAAW/IUPAC).
* Within (honest note: sodium is mononuclidic, so its standard atomic weight is the AME atomic
  mass of ²³Na itself; this is an identity check between two tables, not an independent
  measurement): m(²³Na) = 22.9897692820.
* Excluded: the rounded values 22.99 and 23.
* Calculations: soda ash per tonne of glass with 13 % Na₂O (≈ 222 kg) and CO₂ released by soda
  ash and limestone (≈ 92 + 78 kg); hoop stress p·r/t of a bottle; thermal-shock stress
  EαΔT/(1 − ν) at the standard ΔT = 42 K; Paschen minimum (p·d)min = e·ln(1 + 1/γ)/A and
  Vmin = B·(p·d)min with rough neon constants.
-/

namespace WikiPhysics.OIGlass

axiom arNa : ℝ
axiom ciaaw_sodium : (pm 22.98976928 0.00000002).mem arNa

theorem na23_mass_within_error_bar : (pm 22.98976928 0.00000002).mem (22.9897692820 : ℝ) := by
  unfold pm Bar.mem; constructor <;> norm_num

theorem rounded_22_99_excluded : ¬ (pm 22.98976928 0.00000002).mem (22.99 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem round_23_excluded : ¬ (pm 22.98976928 0.00000002).mem (23 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

/-- Soda ash for 130 kg of Na₂O: 130·M(Na₂CO₃)/M(Na₂O) between 222.3 and 222.4 kg,
and CO₂ released between 92.3 and 92.4 kg, for any Ar(Na) in the bar (Ar(C) = 12.011, Ar(O) = 15.999). -/
theorem soda_ash_per_tonne :
    (222.3 : ℝ) < 130 * (2 * arNa + 12.011 + 3 * 15.999) / (2 * arNa + 15.999) ∧
      130 * (2 * arNa + 12.011 + 3 * 15.999) / (2 * arNa + 15.999) < 222.4 ∧
      (92.3 : ℝ) < 130 * (12.011 + 2 * 15.999) / (2 * arNa + 15.999) ∧
      130 * (12.011 + 2 * 15.999) / (2 * arNa + 15.999) < 92.4 := by
  obtain ⟨h1, h2⟩ := ciaaw_sodium
  have hpos : (0 : ℝ) < 2 * arNa + 15.999 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hpos]; linarith
  · rw [div_lt_iff₀ hpos]; linarith
  · rw [lt_div_iff₀ hpos]; linarith
  · rw [div_lt_iff₀ hpos]; linarith

/-- CO₂ from 100 kg of CaO supplied as limestone (Ar(Ca) = 40.078): between 78.4 and 78.5 kg. -/
theorem limestone_co2 :
    (78.4 : ℝ) < 100 * (12.011 + 2 * 15.999) / (40.078 + 15.999) ∧
      (100 : ℝ) * (12.011 + 2 * 15.999) / (40.078 + 15.999) < 78.5 := by
  constructor <;> norm_num

/-- Hoop stress of a bottle: p = 0.6 MPa, r = 32 mm, t = 2.5 mm gives 7.68 MPa. -/
theorem hoop_stress : (0.6 : ℝ) * 32 / 2.5 = 7.68 := by norm_num

/-- Thermal shock: E = 70 GPa, α = 9 × 10⁻⁶ /K, ν = 0.22, ΔT = 42 K gives about 34 MPa. -/
theorem thermal_shock :
    (33.9 : ℝ) < 70e3 * 9e-6 * 42 / (1 - 0.22) ∧ (70e3 : ℝ) * 9e-6 * 42 / (1 - 0.22) < 34.0 := by
  constructor <;> norm_num

/-- Paschen minimum with A = 4, B = 100, γ = 0.1: ln 11 ∈ (2.397, 2.398) and e ∈ (2.718, 2.7183)
give (p·d)min = e·ln 11 / 4 between 1.62 and 1.63 Torr·cm and Vmin between 162 and 163 V. -/
theorem paschen_minimum (L E : ℝ) (hL : 2.397 < L ∧ L < 2.398) (hE : 2.718 < E ∧ E < 2.7183) :
    (1.62 : ℝ) < E * L / 4 ∧ E * L / 4 < 1.63 ∧ (162 : ℝ) < 100 * (E * L / 4) ∧ 100 * (E * L / 4) < 163 := by
  obtain ⟨l1, l2⟩ := hL; obtain ⟨e1, e2⟩ := hE
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

end WikiPhysics.OIGlass
