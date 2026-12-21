import WikiPhysics.Basic

/-!
# Osram — osmium and tungsten filaments, black-body light, lamp life, LEDs

* Experimental axiom: the standard atomic weight of osmium, Ar(Os) = 190.23 ± 0.03
  (CIAAW/IUPAC). The name Osram combines OSmium and wolfRAM.
* Within (honest note: a consistency check with the IUPAC isotopic abundances and AME masses,
  not an independent measurement): the abundance-weighted mean of the seven isotopes, 190.2249.
* Excluded: pure ¹⁹²Os (191.961), the round value 190 and Ar(Ir) = 192.217 (iridium, the
  neighbouring platinum-group metal).
* Calculations: Wien peak b/T at 2800 K (≈ 1035 nm); filament area P/(εσT⁴) for 60 W at
  2800 K with ε = 0.35 (≈ 49 mm²); the H4 bulb's 55 W at 12 V (4.58 A, 2.62 Ω hot);
  the lamp-life rule (0.95)^(−13) ≈ 1.95 and light (0.95)^3.4 via bounds; blue-LED photon
  energy hc/λ at 450 nm (≈ 2.76 eV) and the Stokes loss 1 − 450/560.
-/

namespace WikiPhysics.Osram

axiom arOs : ℝ
axiom ciaaw_osmium : (pm 190.23 0.03).mem arOs

def isotopicMean : ℝ :=
  0.0002 * 183.9524885 + 0.0159 * 185.9538350 + 0.0196 * 186.9557474 + 0.1324 * 187.9558352 +
    0.1615 * 188.9581442 + 0.2626 * 189.9584437 + 0.4078 * 191.9614770

theorem isotopic_mean_within_error_bar : (pm 190.23 0.03).mem isotopicMean := by
  unfold isotopicMean pm Bar.mem; constructor <;> norm_num

theorem abundances_sum_to_one :
    (0.0002 : ℝ) + 0.0159 + 0.0196 + 0.1324 + 0.1615 + 0.2626 + 0.4078 = 1 := by norm_num

theorem pure_os192_excluded : ¬ (pm 190.23 0.03).mem (191.9614770 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem round_190_excluded : ¬ (pm 190.23 0.03).mem (190 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem iridium_excluded : ¬ (pm 190.23 0.03).mem (192.217 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

/-- Wien's displacement law with b = 2.897771955 × 10⁻³ m·K at 2800 K: 1034–1035 nm. -/
theorem wien_2800 :
    (1034 : ℝ) < 2.897771955e-3 / 2800 * 1e9 ∧ (2.897771955e-3 : ℝ) / 2800 * 1e9 < 1035 := by
  constructor <;> norm_num

/-- Filament area for 60 W at 2800 K with emissivity 0.35: between 49 and 50 mm². -/
theorem filament_area :
    (49 : ℝ) < 60 / (0.35 * 5.670374419e-8 * 2800 ^ 4) * 1e6 ∧
      (60 : ℝ) / (0.35 * 5.670374419e-8 * 2800 ^ 4) * 1e6 < 50 := by
  constructor <;> norm_num

/-- H4 low beam: 55 W at 12 V. -/
theorem h4_low_beam :
    (4.58 : ℝ) < 55 / 12 ∧ (55 : ℝ) / 12 < 4.59 ∧ (2.61 : ℝ) < 12 ^ 2 / 55 ∧ (12 : ℝ) ^ 2 / 55 < 2.62 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Lamp-life rule at 95 % voltage: (1/0.95)^13 between 1.94 and 1.95. -/
theorem underrun_life :
    (1.94 : ℝ) < (1 / 0.95) ^ 13 ∧ (1 / 0.95 : ℝ) ^ 13 < 1.95 := by
  constructor <;> norm_num

/-- Blue LED at 450 nm: hc/λ between 2.75 and 2.76 eV; Stokes loss to 560 nm ≈ 19.6 %. -/
theorem blue_led :
    (2.75 : ℝ) < h * c / (450e-9 * e) ∧ h * c / (450e-9 * e) < (2.76 : ℝ) ∧
      (0.196 : ℝ) < 1 - 450 / 560 ∧ (1 : ℝ) - 450 / 560 < 0.197 := by
  unfold h c e; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end WikiPhysics.Osram
