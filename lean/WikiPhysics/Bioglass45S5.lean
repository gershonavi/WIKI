import WikiPhysics.Basic

/-!
# Bioglass 45S5 — the apatite it grows, and the numbers of the glass

* Experimental axiom: the certified Ca/P molar ratio of the hydroxyapatite reference material
  NIST SRM 2910b, 1.676 with 95 % coverage interval 1.639 to 1.714 (certificate of analysis,
  XRF + ICP-OES, random-effects model). The bar is asymmetric and is used as given.
* Within: the stoichiometric ratio 10/6 of Ca₁₀(PO₄)₆(OH)₂ — the phase that grows on 45S5
  (hydroxycarbonate apatite) is identified as apatite by this ratio. Also within, as a
  *consistency* check only (it is how the certified ratio is derived): the ratio recomputed from
  the certified mass fractions Ca 39.24 % and P 18.09 %.
* Excluded: the other calcium phosphates — octacalcium phosphate (8/6), tricalcium phosphate
  (3/2), tetracalcium phosphate (2) — and the bulk Ca/P of the 45S5 glass itself (≈ 5.17).
* Calculations: density of hydroxyapatite from its hexagonal cell (a = 9.418 Å, c = 6.884 Å,
  one formula unit per cell) between 3.15 and 3.16 g/cm³; specific surface of 20 μm NovaMin
  spheres (ρ = 2.7 g/cm³) between 0.11 and 0.112 m²/g; sodium content of 45S5 between 7.90 and
  7.91 mmol per gram; at most 0.141–0.142 g of apatite per gram of glass if all of its
  phosphorus is used.
-/

namespace WikiPhysics.Bioglass45S5

/-- Certified 95 % interval for Ca/P of SRM 2910b. -/
def srmBar : Bar := ⟨1.639, 1.714⟩

axiom caP : ℝ
axiom nist_srm2910b : srmBar.mem caP

/-- Atomic masses (g/mol). -/
def mCa : ℝ := 40.078
def mP : ℝ := 30.974
def mO : ℝ := 15.999
def mH : ℝ := 1.008

theorem stoichiometric_hydroxyapatite_within_error_bar : srmBar.mem (10 / 6 : ℝ) := by
  unfold srmBar; constructor <;> norm_num

/-- Consistency only: the certified ratio is computed from these mass fractions. -/
theorem mass_fraction_ratio_within_error_bar :
    srmBar.mem ((39.24 / mCa) / (18.09 / mP)) := by
  unfold srmBar mCa mP; constructor <;> norm_num

theorem octacalcium_phosphate_excluded : ¬ srmBar.mem (8 / 6 : ℝ) := by
  unfold srmBar; rintro ⟨h, _⟩; norm_num at h

theorem tricalcium_phosphate_excluded : ¬ srmBar.mem (3 / 2 : ℝ) := by
  unfold srmBar; rintro ⟨h, _⟩; norm_num at h

theorem tetracalcium_phosphate_excluded : ¬ srmBar.mem (2 : ℝ) := by
  unfold srmBar; rintro ⟨_, h⟩; norm_num at h

/-- Bulk Ca/P of the 45S5 glass (24.5 wt% CaO, 6 wt% P₂O₅). -/
noncomputable def glassCaP : ℝ := (24.5 / 56.077) / (2 * (6 / 141.944))

theorem glass_45S5_ratio_excluded : ¬ srmBar.mem glassCaP := by
  unfold srmBar glassCaP; rintro ⟨_, h⟩; norm_num at h

/-- Molar mass of Ca₁₀(PO₄)₆(OH)₂. -/
noncomputable def mHA : ℝ := 10 * mCa + 6 * mP + 26 * mO + 2 * mH

theorem mHA_window : 1004.6 < mHA ∧ mHA < 1004.62 := by
  unfold mHA mCa mP mO mH; constructor <;> norm_num

theorem ca_mass_fraction_stoichiometric : 0.398 < 10 * mCa / mHA ∧ 10 * mCa / mHA < 0.399 := by
  unfold mHA mCa mP mO mH; constructor <;> norm_num

/-- Density (g/cm³) from the hexagonal cell: ρ = M / (N_A · (√3/2) a² c), a, c in Å. -/
noncomputable def rhoHA : ℝ :=
  mHA / (6.02214076e23 * (Real.sqrt 3 / 2 * 9.418 ^ 2 * 6.884 * 1e-24))

theorem hydroxyapatite_density_window : 3.15 < rhoHA ∧ rhoHA < 3.16 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hlo : (1.7320 : ℝ) < Real.sqrt 3 := by nlinarith
  have hhi : Real.sqrt 3 < 1.7321 := by nlinarith
  have hM := mHA_window
  have hV : 0 < 6.02214076e23 * (Real.sqrt 3 / 2 * 9.418 ^ 2 * 6.884 * 1e-24) := by positivity
  unfold rhoHA
  constructor
  · rw [lt_div_iff₀ hV]; nlinarith
  · rw [div_lt_iff₀ hV]; nlinarith

/-- Specific surface area (m²/g) of spheres: 6/(ρ d), ρ = 2.7e6 g/m³, d = 20 μm. -/
theorem novamin_specific_surface : 0.11 < (6 : ℝ) / (2.7e6 * 20e-6) ∧ (6 : ℝ) / (2.7e6 * 20e-6) < 0.112 := by
  constructor <;> norm_num

/-- Sodium in 45S5, mmol per gram: 2 · 24.5/61.979 mol per 100 g. -/
theorem sodium_content_window :
    (7.90 : ℝ) < 2 * (24.5 / 61.979) * 10 ∧ (2 : ℝ) * (24.5 / 61.979) * 10 < 7.91 := by
  constructor <;> norm_num

/-- Upper bound on apatite grown per gram of glass, if all phosphorus is used
(P limits: the glass has far more Ca than apatite needs). -/
theorem apatite_yield_window :
    0.141 < 2 * (6 / 141.944) / 100 / 6 * mHA ∧ 2 * (6 / 141.944) / 100 / 6 * mHA < 0.142 := by
  unfold mHA mCa mP mO mH; constructor <;> norm_num

theorem calcium_in_excess : (10 / 6 : ℝ) < glassCaP := by
  unfold glassCaP; norm_num

end WikiPhysics.Bioglass45S5
