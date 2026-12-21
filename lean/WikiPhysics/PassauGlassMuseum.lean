import WikiPhysics.Basic

/-!
# Passau Glass Museum — iridescent glass (Loetz) as thin-film interference

* Experimental axiom: the standard atomic weight of tin, Ar(Sn) = 118.710 ± 0.007
  (CIAAW/IUPAC); tin chloride fumes give the tin-oxide films of iridescent art glass.
* Within (honest note: a consistency check with the IUPAC isotopic abundances and AME masses,
  not an independent measurement): the abundance-weighted mean of the ten stable isotopes.
* Excluded: pure ¹²⁰Sn (119.902), the round value 119 and 118.69 (the value used before 1983).
* Calculations: quarter-wave film thickness λ/(4n) for 550 nm and n = 2.0 (68.75 nm);
  its reflectance ((1 − n²/n_g)/(1 + n²/n_g))² ≈ 20.2 % against 4.26 % for bare glass;
  half-wave thickness (137.5 nm) gives back the bare-glass reflectance.
-/

namespace WikiPhysics.PassauGlassMuseum

axiom arSn : ℝ
axiom ciaaw_tin : (pm 118.710 0.007).mem arSn

def isotopicMean : ℝ :=
  0.0097 * 111.9048239 + 0.0066 * 113.9027827 + 0.0034 * 114.9033447 + 0.1454 * 115.9017428 +
    0.0768 * 116.9029538 + 0.2422 * 117.9016066 + 0.0859 * 118.9033111 + 0.3258 * 119.9022016 +
    0.0463 * 121.9034438 + 0.0579 * 123.9052766

theorem isotopic_mean_within_error_bar : (pm 118.710 0.007).mem isotopicMean := by
  unfold isotopicMean pm Bar.mem; constructor <;> norm_num

theorem abundances_sum_to_one :
    (0.0097 : ℝ) + 0.0066 + 0.0034 + 0.1454 + 0.0768 + 0.2422 + 0.0859 + 0.3258 + 0.0463 + 0.0579 = 1 := by
  norm_num

theorem pure_sn120_excluded : ¬ (pm 118.710 0.007).mem (119.9022016 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem round_119_excluded : ¬ (pm 118.710 0.007).mem (119 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem old_118_69_excluded : ¬ (pm 118.710 0.007).mem (118.69 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem quarter_wave_thickness : (550 : ℝ) / (4 * 2.0) = 68.75 := by norm_num

/-- Quarter-wave SnO₂ (n = 2.0) on glass (1.52): R ≈ 20.2 %; bare glass ≈ 4.26 %. -/
theorem film_reflectance :
    (0.201 : ℝ) < ((1 - 2.0 ^ 2 / 1.52) / (1 + 2.0 ^ 2 / 1.52)) ^ 2 ∧
      ((1 - 2.0 ^ 2 / 1.52) / (1 + 2.0 ^ 2 / 1.52) : ℝ) ^ 2 < 0.203 ∧
      (0.0425 : ℝ) < ((1 - 1.52) / (1 + 1.52)) ^ 2 ∧ ((1 - 1.52) / (1 + 1.52) : ℝ) ^ 2 < 0.0426 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem half_wave_thickness : (550 : ℝ) / (2 * 2.0) = 137.5 := by norm_num

end WikiPhysics.PassauGlassMuseum
