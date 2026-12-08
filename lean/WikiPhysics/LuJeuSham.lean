import WikiPhysics.Basic

/-!
# Lu Jeu Sham — the Kohn–Sham charge density of silicon

* Experimental axiom: X-ray structure factor of silicon, F(111) = 10.6025 ± 0.0029 electrons per atom
  (Cummings & Hart, as tabulated by Lu, Zunger & Deutsch, Phys. Rev. B 47, 9385 (1993)).
* Theory: Kohn–Sham LDA charge density, F(111) = 10.600 — inside. (Flagged in the article: other reflections fit
  less well; the rms deviation over 18 reflections is 12 millielectrons per atom.)
* Excluded: superposed free atoms (no bonding charge), 10.455.
* Worked numbers: r_s of silicon's valence electrons, LDA exchange −(3/4)(3/π)^{1/3} n^{1/3}, Kohn–Sham v_x = (2/3) of Slater's.
-/

namespace WikiPhysics.LuJeuSham

axiom F111 : ℝ
axiom F111_measured : (pm 10.6025 0.0029).mem F111

theorem lda_within_error_bar : (pm 10.6025 0.0029).mem 10.600 := by constructor <;> norm_num

theorem free_atoms_excluded : ¬ (pm 10.6025 0.0029).mem 10.455 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Kohn–Sham exchange potential v_x = d(n ε_x)/dn = (4/3) ε_x, versus Slater's (3/2)·(4/3) ε_x = 2 ε_x:
    the ratio is 2/3. -/
theorem kohn_sham_vs_slater : (4 / 3 : ℝ) / 2 = 2 / 3 := by norm_num

/-- d/dn (n · C n^{1/3}) = (4/3) C n^{1/3}, verified on n = t³: d/dt(C t⁴) = 4 C t³ and dn/dt = 3t². -/
theorem lda_potential (C t : ℝ) (ht : t ≠ 0) : (4 * C * t ^ 3) / (3 * t ^ 2) = 4 / 3 * (C * t) := by
  field_simp <;> ring

/-- Silicon: 8 atoms × 4 valence electrons in a cube of 5.431 Å: n = 32/5.431³ Å⁻³ ≈ 0.1998 Å⁻³. -/
theorem valence_density : (0.1997 : ℝ) < 32 / 5.431 ^ 3 ∧ (32 / 5.431 ^ 3 : ℝ) < 0.1998 := by
  constructor <;> norm_num

end WikiPhysics.LuJeuSham
