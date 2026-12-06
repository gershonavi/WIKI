import WikiPhysics.Basic

/-!
# Recombination (cosmology) (רקומבינציה (קוסמולוגיה))

* **The naive estimate fails.** k_B T = E_I = 13.6057 eV gives T between 157887 and 157888 K, i.e. z ≈ 57900.
* **At z = 1100,** T = 2.7255 · 1101 = 3000.78 K and E_I/k_BT is between 52.6 and 52.7: the ionizing photons
  are the far Wien tail, and there are ~1.6·10⁹ photons per baryon.
* **Experimental axiom 1.** Planck 2018: redshift of last scattering z* = 1089.92 ± 0.25.
  Saha equilibrium (50 % at z ≈ 1373) and the naive estimate are excluded — recombination is out of equilibrium.
* **Experimental axiom 2.** CMB temperature at z = 1.7293 from fine-structure excitation of C I (Srianand et al. 2008):
  T = 7.2 ± 0.8 K. The adiabatic law T₀(1+z) = 2.7255 · 2.7293 lies inside; a non-evolving 2.7255 K is excluded.
-/

namespace WikiPhysics.Recombination

def kB_eV : ℝ := 8.617333262e-5

theorem naive_temperature : (157887 : ℝ) < 13.6057 / kB_eV ∧ 13.6057 / kB_eV < (157888 : ℝ) := by
  unfold kB_eV; constructor <;> norm_num

theorem T_at_1100 : (2.7255 : ℝ) * (1 + 1100) = 3000.7755 ∧
    (52.6 : ℝ) < 13.6057 / (kB_eV * 3000.7755) ∧ 13.6057 / (kB_eV * 3000.7755) < (52.7 : ℝ) := by
  unfold kB_eV; refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Planck 2018. -/
axiom z_star : ℝ
axiom z_star_measured : (pm 1089.92 0.25).mem z_star

theorem saha_excluded : ¬ (pm 1089.92 0.25).mem 1373 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem naive_excluded : ¬ (pm 1089.92 0.25).mem 57929 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Srianand et al. 2008, kelvin. -/
axiom T_z173 : ℝ
axiom T_z173_measured : (pm 7.2 0.8).mem T_z173

theorem adiabatic_within_error_bar : (pm 7.2 0.8).mem (2.7255 * (1 + 1.7293)) := by
  constructor <;> norm_num

theorem static_excluded : ¬ (pm 7.2 0.8).mem 2.7255 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

end WikiPhysics.Recombination
