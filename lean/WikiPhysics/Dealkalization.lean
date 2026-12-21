import WikiPhysics.Basic

/-!
# Dealkalization — how much sodium a soda-lime surface can give up

* Experimental axiom: sodium mass fraction of NIST SRM 92 (soda-lime glass, low boron),
  9.6 % with 95 % coverage interval 8.8 % to 10.5 % (certificate, 2015). Asymmetric bar,
  used as given.
* Within (indicative — another glass, not a theory): the sodium of NIST SRM 1831 sheet glass,
  13.32 % Na₂O × 2·22.990/61.979 = 9.88 % Na; soda-lime glasses of this family sit in the bar.
* Excluded: a borosilicate (Type I) glass with 4.0 % Na₂O (2.97 % Na), and a fully
  dealkalized silica-rich surface (0 % Na).
* Calculations: sodium per gram of SRM 92 (4.17–4.18 mmol); the alkali titrated in the
  autoclave test of SRM 622, 7.67 mL of 0.02 N H₂SO₄ (0.1534 mmol, 3.52–3.53 mg Na); the
  sodium in the top 10 nm of 0.03 m² of glass (3.1 μmol); a pH 9 rinse of 50 mL holds 0.5 μmol,
  about 16 % of that.
-/

namespace WikiPhysics.Dealkalization

def srm92Na : Bar := ⟨8.8, 10.5⟩

axiom wNa : ℝ
axiom nist_srm92 : srm92Na.mem wNa

theorem sheet_glass_sodium_within_error_bar : srm92Na.mem (13.32 * (2 * 22.990) / 61.979) := by
  unfold srm92Na; constructor <;> norm_num

theorem borosilicate_excluded : ¬ srm92Na.mem (4.0 * (2 * 22.990) / 61.979) := by
  unfold srm92Na; rintro ⟨h, _⟩; norm_num at h

theorem dealkalized_surface_excluded : ¬ srm92Na.mem (0 : ℝ) := by
  unfold srm92Na; rintro ⟨h, _⟩; norm_num at h

theorem sodium_mmol_per_gram : (4.17 : ℝ) < 9.6 / 22.990 * 10 ∧ (9.6 : ℝ) / 22.990 * 10 < 4.18 := by
  constructor <;> norm_num

theorem srm622_titration_mmol : (7.67e-3 : ℝ) * 0.02 * 1000 = 0.1534 := by norm_num

theorem srm622_sodium_mg :
    (3.52 : ℝ) < 7.67e-3 * 0.02 * 22.990 * 1000 ∧ (7.67e-3 : ℝ) * 0.02 * 22.990 * 1000 < 3.53 := by
  constructor <;> norm_num

/-- mol Na in the top 10 nm of 0.03 m² of glass, ρ = 2.5e6 g/m³, 9.6 % Na. -/
theorem surface_layer_sodium :
    (3.1e-6 : ℝ) < 0.03 * 10e-9 * 2.5e6 * 0.096 / 22.990 ∧ (0.03 : ℝ) * 10e-9 * 2.5e6 * 0.096 / 22.990 < 3.2e-6 := by
  constructor <;> norm_num

/-- pH 9 ⇒ [OH⁻] = 10⁻⁵ M; in 50 mL that is 5 × 10⁻⁷ mol, 15–17 % of the top 10 nm. -/
theorem rinse_fraction :
    (0.15 : ℝ) < 1e-5 * 0.05 / (0.03 * 10e-9 * 2.5e6 * 0.096 / 22.990) ∧
      (1e-5 : ℝ) * 0.05 / (0.03 * 10e-9 * 2.5e6 * 0.096 / 22.990) < 0.17 := by
  constructor <;> norm_num

end WikiPhysics.Dealkalization
