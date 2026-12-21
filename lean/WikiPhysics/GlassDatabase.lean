import WikiPhysics.Basic

/-!
# Glass database — a certified composition, a property model, and the size of composition space

* Experimental axiom: SiO₂ mass fraction of NIST SRM 1831 (soda-lime sheet glass),
  73.08 ± 0.08 % (certificate; 95 % combined uncertainty).
* Within (closure — a consistency check of the certified analysis): SiO₂ by difference,
  100 % minus the other nine certified constituents, 73.049 %.
* Excluded: fused silica (100 %), a Roman natron glass (Corning B, 61.6 %) and a medieval
  potash glass (Corning D, 55.24 %) — the database "neighbours" with quite different silica.
* Calculations: the number of compositions on a 1 % grid with k components,
  C(100 + k − 1, k − 1): 5151 for k = 3 and 4,598,126 for k = 5 (already ten times the
  ~422,000 glasses in SciGlass); the Gladstone–Dale estimate n − 1 = ρ Σ kᵢwᵢ for SRM 1831
  with ρ = 2.49 g/cm³ (n between 1.507 and 1.509); 422,000 glasses / 40,000 sources ≈ 10.55.
-/

namespace WikiPhysics.GlassDatabase

axiom sio2 : ℝ
axiom nist_srm1831_sio2 : (pm 73.08 0.08).mem sio2

theorem closure_within_error_bar :
    (pm 73.08 0.08).mem (100 - (13.32 + 8.20 + 3.51 + 1.21 + 0.33 + 0.25 + 0.087 + 0.025 + 0.019)) := by
  constructor <;> norm_num

theorem fused_silica_excluded : ¬ (pm 73.08 0.08).mem (100 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

theorem roman_natron_glass_excluded : ¬ (pm 73.08 0.08).mem (61.6 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

theorem medieval_potash_glass_excluded : ¬ (pm 73.08 0.08).mem (55.24 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

theorem grid_three_components : Nat.choose 102 2 = 5151 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem grid_five_components : Nat.choose 104 4 = 4598126 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem gladstone_dale_index :
    (1.507 : ℝ) < 1 + 2.49 * ((73.08 * 0.207 + 13.32 * 0.181 + 8.20 * 0.225 + 3.51 * 0.200 + 1.21 * 0.207 + 0.33 * 0.189) / 100) ∧
      1 + 2.49 * ((73.08 * 0.207 + 13.32 * 0.181 + 8.20 * 0.225 + 3.51 * 0.200 + 1.21 * 0.207 + 0.33 * 0.189) / 100) < (1.509 : ℝ) := by
  constructor <;> norm_num

theorem glasses_per_source : (422000 : ℝ) / 40000 = 10.55 := by norm_num

end WikiPhysics.GlassDatabase
