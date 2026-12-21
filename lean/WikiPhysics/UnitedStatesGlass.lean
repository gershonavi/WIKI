import WikiPhysics.Basic

/-!
# United States Glass Company — the frozen Glassport furnace and the factory count

* Experimental axiom: the standard atomic weight of arsenic (arsenic oxide was a common fining
  agent in 19th-century pressed glass), Ar(As) = 74.921595 ± 0.000006 (CIAAW/IUPAC).
* Within (honest note: an identity check, arsenic has a single stable isotope, so this only
  compares the CIAAW value with the AME atomic mass of ⁷⁵As, not an independent measurement).
* Excluded: the round value 75 and the value 74.92.
* Calculations: volume of 250 t of glass; heat m·c·ΔT to re-melt it (4.29·10¹¹ J ≈ 119 MWh);
  natural gas needed at 100 % and 30 % efficiency; VFT viscosity of soda-lime glass at 1000 °C
  and 600 °C (working range versus solid); the factory letters (15 in 1891, 20 in all).
-/

namespace WikiPhysics.UnitedStatesGlass

axiom arAs : ℝ
axiom ciaaw_arsenic : (pm 74.921595 0.000006).mem arAs

def massAs75 : ℝ := 74.9215946

theorem identity_within_error_bar : (pm 74.921595 0.000006).mem massAs75 := by
  unfold massAs75 pm Bar.mem; constructor <;> norm_num

theorem round_75_excluded : ¬ (pm 74.921595 0.000006).mem (75 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem value_74_92_excluded : ¬ (pm 74.921595 0.000006).mem (74.92 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

/-- 250 t of glass at 2500 kg/m³ is 100 m³. -/
theorem glass_volume : (250e3 : ℝ) / 2500 = 100 := by norm_num

/-- Heat to bring 250 t from 20 °C to 1450 °C with c = 1200 J/(kg·K): 4.29·10¹¹ J. -/
theorem remelt_heat : (250e3 : ℝ) * 1200 * (1450 - 20) = 4.29e11 := by norm_num

/-- …which is 119.1–119.2 MWh. -/
theorem remelt_mwh : (119.1 : ℝ) < 4.29e11 / 3.6e9 ∧ (4.29e11 / 3.6e9 : ℝ) < 119.2 := by
  constructor <;> norm_num

/-- Natural gas (50 MJ/kg): 8580 kg at 100 % efficiency, 28 600 kg at 30 %. -/
theorem gas_ideal : (4.29e11 : ℝ) / 50e6 = 8580 := by norm_num
theorem gas_real : (4.29e11 : ℝ) / 50e6 / 0.3 = 28600 := by norm_num

/-- VFT model log₁₀η = −2.66 + 4545/(T − 253): 3.4–3.5 at 1000 °C (workable)… -/
theorem viscosity_1000 :
    (3.4 : ℝ) < -2.66 + 4545 / (1000 - 253) ∧ (-2.66 + 4545 / (1000 - 253) : ℝ) < 3.5 := by
  constructor <;> norm_num

/-- …and above 10.4 at 600 °C (practically solid). -/
theorem viscosity_600 : (10.4 : ℝ) < -2.66 + 4545 / (600 - 253) := by norm_num

/-- Factory letters: 15 in 1891 (A–P without I), 3 more in 1892, Gas City and Glassport: 20. -/
theorem factory_count : (15 : ℕ) + 3 + 1 + 1 = 20 := by norm_num

end WikiPhysics.UnitedStatesGlass
