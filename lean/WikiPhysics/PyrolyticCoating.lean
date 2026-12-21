import WikiPhysics.Basic

/-!
# Pyrolytic coating — fluorine-doped tin oxide hard-coat low-e glass

* Experimental axiom: the standard atomic weight of fluorine, Ar(F) = 18.998403162 ± 0.000000005
  (CIAAW/IUPAC); fluorine is the dopant that makes pyrolytic SnO₂ conductive.
* Within (honest note: fluorine is mononuclidic, so this is an identity check between the
  CIAAW value and the AME atomic mass of ¹⁹F, not an independent measurement): 18.9984031621.
* Excluded: the round value 19, 18.9984 (rounded) and Ar(Ne) = 20.180.
* Calculations: emissivity of a conducting film from its sheet resistance,
  A = 4R_sZ₀/(Z₀ + 2R_s)² and the small-R_s limit 4R_s/Z₀, for 15 Ω/□ with Z₀ = 376.73 Ω;
  radiative conductance of a cavity with one surface at ε = 0.15 against 0.84;
  molar mass of SnO₂ (Ar(Sn) = 118.710); deposition rate for 300 nm in 5 s.
-/

namespace WikiPhysics.PyrolyticCoating

axiom arF : ℝ
axiom ciaaw_fluorine : (pm 18.998403162 0.000000005).mem arF

theorem f19_mass_within_error_bar : (pm 18.998403162 0.000000005).mem (18.9984031621 : ℝ) := by
  unfold pm Bar.mem; constructor <;> norm_num

theorem round_19_excluded : ¬ (pm 18.998403162 0.000000005).mem (19 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem rounded_excluded : ¬ (pm 18.998403162 0.000000005).mem (18.9984 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem neon_excluded : ¬ (pm 18.998403162 0.000000005).mem (20.180 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

/-- Emissivity of a 15 Ω/□ film: full thin-film formula ≈ 0.137, small-R_s limit ≈ 0.159. -/
theorem fto_emissivity :
    (0.136 : ℝ) < 4 * 15 * 376.73 / (376.73 + 2 * 15) ^ 2 ∧
      (4 : ℝ) * 15 * 376.73 / (376.73 + 2 * 15) ^ 2 < 0.137 ∧
      (0.159 : ℝ) < 4 * 15 / 376.73 ∧ (4 : ℝ) * 15 / 376.73 < 0.160 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Cavity radiative conductance at 288 K with ε = 0.15 against 0.84: between 0.79 and 0.80 W/m²K. -/
theorem cavity_conductance :
    (0.79 : ℝ) < 4 * 5.670374419e-8 * 288 ^ 3 / (1 / 0.15 + 1 / 0.84 - 1) ∧
      4 * 5.670374419e-8 * 288 ^ 3 / (1 / 0.15 + 1 / 0.84 - 1) < (0.80 : ℝ) := by
  constructor <;> norm_num

theorem sno2_molar_mass : (118.710 : ℝ) + 2 * 15.999 = 150.708 := by norm_num

theorem deposition_rate : (300 : ℝ) / 5 = 60 := by norm_num

end WikiPhysics.PyrolyticCoating
